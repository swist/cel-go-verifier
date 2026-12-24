package verifier

import (
	"fmt"
	"math"
	"math/big"
	"strconv"

	"cel.dev/cel-go/common/ast"
	"cel.dev/cel-go/common/operators"
	"cel.dev/cel-go/common/types"

	"github.com/swist/cel-go-verifier/smt"
)

// operatorTranslator maps CEL operators and axiomatized functions to Z3.
type operatorTranslator struct {
	x        *translationContext
	c        *smt.Context
	ts       *TypeSystem
	tcg      *typeConstraintGenerator
	registry *functionRegistry
	limit    int
	equality *celEquality
}

func newOperatorTranslator(x *translationContext, r *functionRegistry) *operatorTranslator {
	return &operatorTranslator{x: x, c: x.c, ts: x.ts, tcg: x.tcg, registry: r, limit: x.unrollLimit,
		equality: newCelEquality(x)}
}

var knownOperators = map[string]bool{
	operators.Conditional: true, operators.LogicalAnd: true, operators.LogicalOr: true,
	operators.LogicalNot: true, operators.Equals: true, operators.NotEquals: true,
	operators.Less: true, operators.LessEquals: true, operators.Greater: true, operators.GreaterEquals: true,
	operators.Add: true, operators.Subtract: true, operators.Multiply: true, operators.Divide: true,
	operators.Modulo: true, operators.Negate: true, operators.Index: true, operators.OptIndex: true,
	operators.OptSelect: true, operators.In: true, operators.OldIn: true, operators.NotStrictlyFalse: true,
	operators.OldNotStrictlyFalse: true, operators.Has: true, operators.All: true, operators.Exists: true,
	operators.ExistsOne: true, "existsOne": true, operators.Map: true, operators.Filter: true,
}

func overloadIDs(a *ast.AST, e ast.Expr) []string {
	if r, ok := a.ReferenceMap()[e.ID()]; ok && r != nil {
		return r.OverloadIDs
	}
	return nil
}

func isOnlyOverload(ids []string, id string) bool { return len(ids) == 1 && ids[0] == id }

// translateFunctionCall translates an operator or axiomatized call; ok is false for uninterpreted calls.
func (o *operatorTranslator) translateFunctionCall(fn string, args []tv, e ast.Expr, a *ast.AST) (tv, bool) {
	c, ts := o.c, o.ts
	ids := overloadIDs(a, e)
	if isOnlyOverload(ids, "optional_or_optional") {
		return o.translateOptionalOr(fn, args, a, false), true
	}
	if isOnlyOverload(ids, "optional_orValue_value") {
		return o.translateOptionalOr(fn, args, a, true), true
	}
	isOp := knownOperators[fn]
	z3Args := make([]*smt.Term, len(args))
	argApprox := make([]*smt.Term, len(args))
	for i, arg := range args {
		z3Args[i] = arg.z3
		argApprox[i] = arg.approx
	}
	var chain tv
	if isOp {
		chain = o.translateOperatorCall(fn, args, a)
	} else {
		chain = propagateStrict(ts, fn, ts.MkError(), nil, c.MkFalse(), args)
	}
	ref := a.ReferenceMap()[e.ID()]
	decl, ok := o.registry.decls[fn]
	if !ok {
		return chain, isOp
	}
	// A candidate overload without an axiom (e.g. a custom overload of a
	// standard operator) is treated as an uninterpreted call, rather than
	// falling through to the type-mismatch error.
	if ref != nil {
		for _, id := range ref.OverloadIDs {
			if _, ok := o.registry.translators[id]; !ok {
				return tv{}, false
			}
		}
	}
	// A list literal always has runtime kind list even if an element is unverified.
	hasUnverifiedKind := false
	for _, arg := range args {
		if !arg.mayHaveUnverifiedEntry(c).IsFalse() && !arg.isLiteral(ast.ListKind) {
			hasUnverifiedKind = true
		}
	}
	matched := false
	cur := chain.z3
	curApprox := chain.approx
	// Errors are replaced by the next matching overload, so the ITE chain is
	// built from the last overload.
	for i := len(decl.Overloads) - 1; i >= 0; i-- {
		ov := decl.Overloads[i]
		// Skips the ITE soup where the exact signature is known.
		if !hasUnverifiedKind && ref != nil && len(ref.OverloadIDs) > 0 && !contains(ref.OverloadIDs, ov.ID) {
			continue
		}
		if len(ov.Params) != len(args) {
			continue
		}
		t, ok := o.registry.translators[ov.ID]
		if !ok {
			continue
		}
		res, ok := t(c, ts, o.x.addConstraint, z3Args, argApprox)
		if !ok {
			continue
		}
		matched = true
		guards := make([]*smt.Term, len(z3Args))
		for i, z := range z3Args {
			guards[i] = o.mkTypeGuard(z, ov.Params[i])
		}
		guard := MkAndFlattened(c, guards...)
		if guard.IsTrue() && len(z3Args) == 1 && z3Args[0] == res.Value {
			return tv{z3: res.Value, approx: res.Approx, unverified: args[0].unverified}, true
		}
		cur = c.MkITE(guard, res.Value, cur)
		curApprox = c.MkITE(guard, o.attributeApproximation(fn, res.Approx, argApprox), curApprox)
	}
	if !matched {
		return chain, isOp
	}
	if fn == operators.In {
		lhs, list := args[0], args[1]
		curApprox = MkOrFlattened(c, curApprox, o.constrainInWitnessTypes(lhs, list, a))
		isList := ts.IsList(list.z3)
		if isExactEquality(types.NewListType(o.x.guaranteedTypeOf(lhs, a)), o.x.guaranteedTypeOf(list, a)) {
			// IN_LIST matched by terms, but a miss may be past the unroll limit,
			// where elements aren't constrained to the element type.
			length := c.MkLength(ts.GetSeq(ts.GetListRef(list.z3)))
			curApprox = MkOrFlattened(c, curApprox, o.x.recordUnrollLimitApproximation(MkAndFlattened(c,
				isList, c.MkGt(length, c.MkInt(int64(o.limit))), c.MkNot(ts.isTrue(cur)))))
		} else if list.staticType(a).Kind() != types.MapKind {
			// Performance only: maps never take the list overload.
			var taints []*smt.Term
			found := o.equality.listMembership(lhs, list, a, &taints)
			cur = c.MkITE(isList, ts.WrapBool(found), cur)
			curApprox = MkOrFlattened(c, curApprox, c.MkAnd(isList, MkOrFlattened(c, taints...)))
		}
	}
	unverified := make([]*smt.Term, len(args))
	for i, arg := range args {
		unverified[i] = arg.mayHaveUnverifiedEntry(c)
	}
	return tv{z3: ts.propagateErrorAndUnknown(fn, cur, z3Args, z3Args), approx: curApprox,
		unverified: MkOrFlattened(c, unverified...)}, true
}

func contains(xs []string, s string) bool {
	for _, x := range xs {
		if x == s {
			return true
		}
	}
	return false
}

// attributeApproximation records the part of an overload's approximation it adds itself.
func (o *operatorTranslator) attributeApproximation(fn string, approx *smt.Term, argApprox []*smt.Term) *smt.Term {
	c := o.c
	// A literal true can't be substituted without also replacing the overload's own.
	var substitutable []*smt.Term
	for _, a := range argApprox {
		if !a.IsTrue() {
			substitutable = append(substitutable, a)
		}
	}
	own := o.x.recordCallApproximation(fn, c.Simplify(o.x.withoutApproximation(approx, substitutable)))
	inherited := MkAndFlattened(c, approx, MkOrFlattened(c, argApprox...))
	return MkOrFlattened(c, own, inherited)
}

// constrainInWitnessTypes constrains keys the `in` axiom may find in a
// declared map to its key type, and returns where the result stays approximate.
func (o *operatorTranslator) constrainInWitnessTypes(lhsTV, rhsTV tv, a *ast.AST) *smt.Term {
	c, ts := o.c, o.ts
	lhs, rhs := lhsTV.z3, rhsTV.z3
	rhsType := o.x.guaranteedTypeOf(rhsTV, a)
	if rhsType.Kind() == types.MapKind {
		// IN_MAP probes lhs and its numeric counterparts, which type constraints
		// unrolled up to the limit don't cover.
		presence := ts.GetMapPresence(ts.GetMapRef(rhs))
		for _, k := range ts.equalKeys(lhs) {
			o.x.addConstraint(c.MkImplies(
				c.MkAnd(ts.IsMap(rhs), k.Cond, c.MkSelect(presence, k.Key)),
				o.tcg.forType(k.Key, mapKeyType(rhsType))))
		}
		return o.x.isTruncatedMap(rhs)
	}
	// On lists, IN_LIST is exact (lhs has the element type, which compares by
	// terms), or else listMembership compares by CEL equality.
	return c.MkAnd(ts.IsMap(rhs), MkOrFlattened(c,
		o.x.isTruncatedMap(rhs), o.equality.mayObserveTruncatedTypeConstraint(a, lhsTV, rhsTV)))
}

// translateOptionalOr translates receiver.or(alternative), or orValue if
// unwrap, which only evaluates the alternative if the receiver is empty.
func (o *operatorTranslator) translateOptionalOr(fn string, args []tv, a *ast.AST, unwrap bool) tv {
	c, ts := o.c, o.ts
	receiver, alternative := args[0], args[1]
	ref := ts.GetOptionalRef(receiver.z3)
	hasValue := propagateStrict(ts, fn,
		ts.WithRuntimeError(ts.WrapBool(ts.OptHasValue(ref)), c.MkNot(ts.IsOptional(receiver.z3))),
		nil, c.MkFalse(), []tv{receiver})
	present := receiver
	if unwrap {
		present = receiver.withZ3Expr(ts.GetOptionalValue(ref), nil)
	}
	alt := alternative.z3
	absent := alternative
	if !unwrap {
		// isUnknown is untested: a model can't be forced to make an unknown input unknown.
		absent = alternative.withZ3Expr(c.MkITE(c.MkOr(ts.IsOptional(alt), ts.IsUnknown(alt)), alt, ts.MkError()), nil)
	}
	return o.translateConditional([]tv{hasValue, present, absent}, a)
}

func (o *operatorTranslator) mkTypeGuard(arg *smt.Term, t *types.Type) *smt.Term {
	ts := o.ts
	switch t.Kind() {
	case types.ListKind:
		return ts.IsList(arg)
	case types.MapKind:
		return ts.IsMap(arg)
	case types.AnyKind, types.TypeParamKind, types.DynKind:
		return o.c.MkTrue()
	case types.IntKind:
		return ts.IsInt(arg)
	case types.TimestampKind:
		return ts.IsTimestamp(arg)
	case types.DurationKind:
		return ts.IsDuration(arg)
	case types.UintKind:
		return ts.IsUint(arg)
	case types.DoubleKind:
		return ts.IsDouble(arg)
	case types.BoolKind:
		return ts.IsBool(arg)
	case types.StringKind:
		return ts.IsString(arg)
	case types.BytesKind:
		return ts.IsBytes(arg)
	case types.StructKind:
		return ts.IsStruct(arg)
	case types.NullTypeKind:
		return ts.IsNull(arg)
	case types.TypeKind:
		return ts.IsType(arg)
	case types.OpaqueKind:
		if t.TypeName() == optionalTypeName {
			return ts.IsOptional(arg)
		}
		return ts.IsOpaque(arg, t.TypeName())
	}
	panic(fmt.Sprintf("verifier: unsupported type for dynamic type guard: %v", t))
}

func (o *operatorTranslator) translateOperatorCall(op string, args []tv, a *ast.AST) tv {
	n := len(args)
	switch op {
	case operators.Negate, operators.LogicalNot, operators.NotStrictlyFalse, operators.OldNotStrictlyFalse:
		if n != 1 {
			panic(fmt.Sprintf("malformed AST: operator %s expects 1 argument, got %d", op, n))
		}
	case operators.Conditional:
		if n != 3 {
			panic(fmt.Sprintf("malformed AST: operator %s expects 3 arguments, got %d", op, n))
		}
	case operators.LogicalAnd, operators.LogicalOr:
		if n < 2 {
			panic(fmt.Sprintf("malformed AST: operator %s expects at least 2 arguments, got %d", op, n))
		}
	default:
		if n != 2 {
			panic(fmt.Sprintf("malformed AST: operator %s expects 2 arguments, got %d", op, n))
		}
	}
	ts := o.ts
	switch op {
	case operators.LogicalAnd:
		return o.translateLogicalAndOr(args, true)
	case operators.LogicalOr:
		return o.translateLogicalAndOr(args, false)
	case operators.LogicalNot:
		return o.translateLogicalNot(args, a)
	case operators.Equals, operators.NotEquals:
		return o.equality.translate(args[0], args[1], a, op == operators.Equals, false)
	case operators.Negate, operators.Less, operators.Greater, operators.LessEquals, operators.GreaterEquals,
		operators.Add, operators.Subtract, operators.Multiply, operators.Divide, operators.Modulo,
		operators.In:
		// A type mismatch in an operator the axioms don't handle.
		return propagateStrictOp(ts, op, ts.MkError(), args...)
	case operators.Index, operators.OptIndex:
		return o.translateIndex(args, a, op)
	case operators.Conditional:
		return o.translateConditional(args, a)
	case operators.NotStrictlyFalse, operators.OldNotStrictlyFalse:
		return o.translateNotStrictlyFalse(args)
	}
	return propagateStrictOp(ts, op, ts.MkUnknown(), args...).
		withApproximation(o.c, o.x.recordCallApproximation(op, o.c.MkTrue()))
}

func (o *operatorTranslator) translateLogicalAndOr(args []tv, isAnd bool) tv {
	r := args[0]
	for _, b := range args[1:] {
		r = o.binaryLogical(r, b, isAnd)
	}
	return r
}

func (o *operatorTranslator) binaryLogical(a, b tv, isAnd bool) tv {
	c, ts := o.c, o.ts
	aIsBool, bIsBool := ts.IsBool(a.z3), ts.IsBool(b.z3)
	aTrue := c.MkAnd(aIsBool, ts.UnwrapBool(a.z3))
	bTrue := c.MkAnd(bIsBool, ts.UnwrapBool(b.z3))
	aFalse := c.MkAnd(aIsBool, c.MkNot(ts.UnwrapBool(a.z3)))
	bFalse := c.MkAnd(bIsBool, c.MkNot(ts.UnwrapBool(b.z3)))
	var hasMatch, aMatch, bMatch *smt.Term
	if isAnd {
		hasMatch, aMatch, bMatch = c.MkOr(aFalse, bFalse), aFalse, bFalse
	} else {
		hasMatch, aMatch, bMatch = c.MkOr(aTrue, bTrue), aTrue, bTrue
	}
	aUnk, bUnk := ts.IsUnknown(a.z3), ts.IsUnknown(b.z3)
	hasUnknown := c.MkOr(aUnk, bUnk)
	// Non-boolean operands are no-overload errors.
	hasError := c.MkOr(c.MkNot(c.MkOr(aIsBool, ts.IsUnknown(a.z3))), c.MkNot(c.MkOr(bIsBool, ts.IsUnknown(b.z3))))
	hasSafeMatch := c.MkOr(c.MkAnd(aMatch, c.MkNot(a.approx)), c.MkAnd(bMatch, c.MkNot(b.approx)))
	opName := operators.LogicalOr
	if isAnd {
		opName = operators.LogicalAnd
	}
	var unknownResult *smt.Term
	if ts.isParameterizingUnknowns() {
		unknownResult = ts.mkParameterizedUnknown(opName, []*smt.Term{a.z3, b.z3})
	} else {
		unknownResult = c.MkITE(ts.IsUnknown(a.z3), a.z3, b.z3)
	}
	res := NewSwitch(c).
		Case(hasMatch, ts.MkBool(!isAnd)).
		Case(hasUnknown, unknownResult).
		Case(hasError, ts.MkError()).
		Build(ts.MkBool(isAnd))
	// An exact short-circuiting operand alone decides the result. Otherwise, an
	// approximate operand may really be the absorbing value.
	taint := MkAndFlattened(c, MkNotFlattened(c, hasSafeMatch), MkOrFlattened(c, a.approx, b.approx))
	return tv{z3: res, approx: taint}
}

func (o *operatorTranslator) translateLogicalNot(args []tv, a *ast.AST) tv {
	c, ts := o.c, o.ts
	arg := args[0]
	base := ts.WrapBool(c.MkNot(ts.UnwrapBool(arg.z3)))
	if !isExactly(arg.staticType(a), types.BoolType) {
		base = ts.WithRuntimeError(base, c.MkNot(ts.IsBool(arg.z3)))
	}
	return propagateStrictOp(ts, operators.LogicalNot, base, args...)
}

// indexAccess is a list element or map value, read without regard to optionals.
type indexAccess struct{ valid, found, value *smt.Term }

func (o *operatorTranslator) listAccess(lhs, rhs *smt.Term) indexAccess {
	c, ts := o.c, o.ts
	seq := ts.GetSeq(ts.GetListRef(lhs))
	idx := ts.GetInt(rhs)
	return indexAccess{
		c.MkAnd(ts.IsList(lhs), ts.IsInt(rhs)),
		c.MkAnd(c.MkGe(idx, c.MkInt(0)), c.MkLt(idx, c.MkLength(seq))),
		c.MkNth(seq, idx),
	}
}

func (o *operatorTranslator) mapAccess(lhs, rhs *smt.Term) indexAccess {
	ts := o.ts
	eks := ts.equalKeys(rhs)
	return indexAccess{ts.IsMap(lhs), ts.hasEqualKey(lhs, eks), ts.valueAtEqualKey(lhs, eks)}
}

// indexAccess looks up rhs in the list or map lhs of type containerType,
// skipping element type constraints when lhsUnverified holds.
func (o *operatorTranslator) indexAccess(lhs, lhsUnverified, rhs *smt.Term, containerType *types.Type) indexAccess {
	c := o.c
	l, m := o.listAccess(lhs, rhs), o.mapAccess(lhs, rhs)
	acc := indexAccess{c.MkOr(l.valid, m.valid), c.MkITE(l.valid, l.found, m.found), c.MkITE(l.valid, l.value, m.value)}
	isRead := c.MkAnd(acc.valid, acc.found)
	o.x.constrainValidValue(isRead, acc.value)
	var elemType *types.Type
	switch containerType.Kind() {
	case types.MapKind:
		elemType = mapValueType(containerType)
	case types.ListKind:
		elemType = listElemType(containerType)
	}
	if elemType != nil {
		o.x.addConstraint(c.MkImplies(MkAndFlattened(c, isRead, MkNotFlattened(c, lhsUnverified)),
			o.tcg.forType(acc.value, elemType)))
	}
	return acc
}

// translateIndex translates lhs[rhs] or lhs[?rhs], per op. An optional lhs is
// indexed optionally (e.g. optional.of([])[0] is optional.none()).
func (o *operatorTranslator) translateIndex(args []tv, a *ast.AST, op string) tv {
	c, ts := o.c, o.ts
	lhs, rhs := args[0], args[1]
	lhsType := types.DynType
	if lhs.expr != nil {
		lhsType = exprType(a, lhs.expr)
	}
	containerType := lhsType
	if isOptionalType(lhsType) {
		containerType = lhsType.Parameters()[0]
	}
	lz, rz := lhs.z3, rhs.z3
	isOptLhs := ts.IsOptional(lz)
	ref := ts.GetOptionalRef(lz)
	lhsHasValue := ts.OptHasValue(ref)
	lz = c.MkITE(isOptLhs, ts.GetOptionalValue(ref), lz)
	// An empty optional's value can't be read, so constraining it is harmless.
	acc := o.indexAccess(lz, lhs.mayHaveUnverifiedEntry(c), rz, containerType)
	element := c.MkITE(c.MkAnd(acc.valid, acc.found), acc.value, ts.MkError())
	optElement := c.MkITE(acc.valid,
		c.MkITE(acc.found, o.x.mkOptionalOf(acc.value), ts.MkOptionalNone()), ts.MkError())
	nonOpt := element
	if op == operators.OptIndex {
		nonOpt = optElement
	}
	actual := c.MkITE(isOptLhs, c.MkITE(lhsHasValue, optElement, ts.MkOptionalNone()), nonOpt)
	listTrunc := o.x.recordUnrollLimitApproximation(c.MkAnd(
		ts.IsList(lz),
		ts.IsInt(rz),
		c.MkGe(ts.GetInt(rz), c.MkInt(int64(o.limit))),
		c.MkLt(ts.GetInt(rz), c.MkLength(ts.GetSeq(ts.GetListRef(lz))))))
	mapTrunc := o.x.isTruncatedMap(lz)
	return propagateStrictOp(ts, op, actual, args...).
		withApproximation(c, MkOrFlattened(c, listTrunc, mapTrunc))
}

func (o *operatorTranslator) translateConditional(args []tv, a *ast.AST) tv {
	c, ts := o.c, o.ts
	cond, t, f := args[0], args[1], args[2]
	condTrue := c.MkAnd(ts.IsBool(cond.z3), ts.UnwrapBool(cond.z3))
	hasError := ts.IsError(cond.z3)
	hasUnknown := ts.IsUnknown(cond.z3)
	if !isExactly(cond.staticType(a), types.BoolType) {
		hasError = c.MkOr(hasError, c.MkNot(ts.IsBool(cond.z3)))
	}
	unknownResult := cond.z3
	if ts.isParameterizingUnknowns() {
		unknownResult = ts.mkParameterizedUnknown(operators.Conditional, []*smt.Term{cond.z3, t.z3, f.z3})
	}
	res := NewSwitch(c).
		Case(hasUnknown, unknownResult).
		Case(hasError, ts.MkError()).
		Case(condTrue, t.z3).
		Build(f.z3)
	safeError := c.MkAnd(hasError, c.MkNot(cond.approx))
	safeUnknown := c.MkAnd(hasUnknown, c.MkNot(cond.approx))
	taint := NewSwitch(c).
		Case(hasUnknown, c.MkNot(safeUnknown)).
		Case(hasError, c.MkNot(safeError)).
		Case(condTrue, c.MkOr(cond.approx, t.approx)).
		Build(c.MkOr(cond.approx, f.approx))
	unverified := NewSwitch(c).
		Case(condTrue, t.mayHaveUnverifiedEntry(c)).
		Build(f.mayHaveUnverifiedEntry(c))
	return tv{z3: res, approx: taint, unverified: unverified}
}

func (o *operatorTranslator) translateNotStrictlyFalse(args []tv) tv {
	c, ts := o.c, o.ts
	arg := args[0]
	isFalse := c.MkAnd(ts.IsBool(arg.z3), c.MkNot(ts.UnwrapBool(arg.z3)))
	return tv{z3: ts.WrapBool(c.MkNot(isFalse)), approx: arg.approx}
}

func isMathematicalInteger(v float64) bool {
	return !math.IsInf(v, 0) && !math.IsNaN(v) && v == math.RoundToEven(v)
}

// matchingIntRange returns the int64s equal to the double v.
func matchingIntRange(v float64) *intRange {
	if !isMathematicalInteger(v) || v < -twoTo63 || v > twoTo63 {
		return nil
	}
	lo := javaLong(v)
	for lo > math.MinInt64 && float64(lo-1) == v {
		lo--
	}
	hi := javaLong(v)
	for hi < math.MaxInt64 && float64(hi+1) == v {
		hi++
	}
	return &intRange{strconv.FormatInt(lo, 10), strconv.FormatInt(hi, 10)}
}

// javaLong converts like Java's (long) cast, saturating at the int64 bounds.
func javaLong(v float64) int64 {
	if v >= twoTo63 {
		return math.MaxInt64
	}
	if v <= -twoTo63 {
		return math.MinInt64
	}
	return int64(v)
}

// matchingUintRange returns the uint64s equal to the double v.
func matchingUintRange(v float64) *intRange {
	if !isMathematicalInteger(v) || v < 0 || v > twoTo64 {
		return nil
	}
	var u uint64
	if v < twoTo63 {
		u = uint64(int64(v))
	} else {
		u = uint64(javaLong(v-twoTo63)) ^ (1 << 63)
	}
	toF := func(x uint64) float64 { f, _ := new(big.Float).SetUint64(x).Float64(); return f }
	lo := u
	for lo != 0 && toF(lo-1) == v {
		lo--
	}
	hi := u
	for hi != math.MaxUint64 && toF(hi+1) == v {
		hi++
	}
	return &intRange{strconv.FormatUint(lo, 10), strconv.FormatUint(hi, 10)}
}

func isContainerLiteral(e ast.Expr) bool { return e.Kind() == ast.ListKind || e.Kind() == ast.MapKind }
