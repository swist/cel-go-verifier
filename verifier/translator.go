package verifier

import (
	"sort"
	"strconv"
	"strings"

	"cel.dev/cel-go/common/ast"
	"cel.dev/cel-go/common/operators"
	"cel.dev/cel-go/common/types"
	"cel.dev/cel-go/common/types/ref"

	"github.com/swist/cel-go-verifier/smt"
)

// astTranslator translates checked CEL ASTs to Z3 terms over the CelValue
// datatype. One translator must translate every AST of a query, so that
// uninterpreted functions and constraints are shared.
type astTranslator struct {
	c             *smt.Context
	ts            *TypeSystem
	x             *translationContext
	tcg           *typeConstraintGenerator
	ops           *operatorTranslator
	comps         *comprehensionTranslator
	structs       *structTranslator
	selects       *selectTranslator
	unknownIdents map[string]bool
	listLiterals  map[*smt.Term]*smt.Term
	enumTypeNames []string
}

// defaultTypeNames are the names of cel-java's DefaultTypeProvider types, in order.
var defaultTypeNames = []string{
	"bool", "bytes", "double", "google.protobuf.Duration", "int", "null_type", "string",
	"google.protobuf.Timestamp", "uint", "list", "map", "type", "optional_type",
}

// builtinNonMessageTypeNames are the runtime type names that never name a struct, in cel-java's order.
var builtinNonMessageTypeNames = append(append([]string(nil), defaultTypeNames...),
	"dyn", "google.protobuf.NullValue", "google.protobuf.Any", "google.protobuf.ListValue",
	"google.protobuf.Struct", "google.protobuf.Value", "google.protobuf.FloatValue",
	"google.protobuf.Int32Value", "google.protobuf.Int64Value", "google.protobuf.StringValue",
	"google.protobuf.BoolValue", "google.protobuf.BytesValue", "google.protobuf.DoubleValue",
	"google.protobuf.UInt32Value", "google.protobuf.UInt64Value")

// fallibleTimeOverloads are the timestamp and duration accessors that may fail at runtime.
var fallibleTimeOverloads = map[string]bool{}

func init() {
	for _, id := range []string{
		"timestamp_to_year", "timestamp_to_year_with_tz", "timestamp_to_month", "timestamp_to_month_with_tz",
		"timestamp_to_day_of_year", "timestamp_to_day_of_year_with_tz", "timestamp_to_day_of_month",
		"timestamp_to_day_of_month_with_tz", "timestamp_to_day_of_month_1_based",
		"timestamp_to_day_of_month_1_based_with_tz", "timestamp_to_day_of_week",
		"timestamp_to_day_of_week_with_tz", "timestamp_to_hours", "timestamp_to_hours_with_tz",
		"duration_to_hours", "timestamp_to_minutes", "timestamp_to_minutes_with_tz", "duration_to_minutes",
		"timestamp_to_seconds", "timestamp_to_seconds_with_tz", "duration_to_seconds",
		"timestamp_to_milliseconds", "timestamp_to_milliseconds_with_tz", "duration_to_milliseconds",
	} {
		fallibleTimeOverloads[id] = true
	}
}

func newASTTranslator(c *smt.Context, limit int, unknownIdents map[string]bool, r *functionRegistry, tp TypeProvider, parameterizeUnknowns bool) *astTranslator {
	typeNames := append([]string(nil), defaultTypeNames...)
	seen := map[string]bool{}
	for _, n := range typeNames {
		seen[n] = true
	}
	for _, n := range tp.StructTypeNames() {
		if !isWellKnownType(n) && !seen[n] {
			seen[n] = true
			typeNames = append(typeNames, n)
		}
	}
	ts := NewTypeSystem(c, parameterizeUnknowns, typeNames...)
	x := newTranslationContext(c, ts, limit, tp)
	t := &astTranslator{c: c, ts: ts, x: x, tcg: x.tcg, unknownIdents: unknownIdents, listLiterals: map[*smt.Term]*smt.Term{}}
	t.ops = newOperatorTranslator(x, r)
	t.comps = &comprehensionTranslator{x: x, c: c, ts: ts, limit: limit, tr: t}
	t.structs, t.selects = newStructTranslators(x, tp, t)
	return t
}

// typeConstraints returns all the constraints accumulated across translated
// ASTs; call after translating every AST of the query.
func (t *astTranslator) typeConstraints() []*smt.Term {
	c, ts := t.c, t.ts
	all := append([]*smt.Term(nil), t.x.constraints...)
	seen := map[*smt.Term]bool{}
	for _, k := range all {
		seen[k] = true
	}
	add := func(k *smt.Term) {
		if !seen[k] {
			seen[k] = true
			all = append(all, k)
		}
	}
	if t.x.hasObservedTruncatedTypeConstraint {
		add(c.MkEq(t.x.anyTruncatedTypeConstraint, t.tcg.anyTruncatedTypeConstraint()))
	}
	if ts.hasValidStructTypeConstraint() {
		for _, n := range builtinNonMessageTypeNames {
			add(ts.isNonStructTypeName(n))
		}
		for _, n := range t.enumTypeNames {
			add(ts.isNonStructTypeName(n))
		}
	}
	for _, k := range t.x.truncatedFieldRulePropagations() {
		add(k)
	}
	return all
}

func (t *astTranslator) bindSymbol(name string, v tv) { t.x.bindSymbol(name, v) }

func (t *astTranslator) translate(a *ast.AST) tv {
	var res tv
	if idx, result, ok := extractBlock(a.Expr()); ok {
		res = t.translateBlock(idx, 0, result, a)
	} else {
		res = t.translateExpr(a.Expr(), a)
	}
	visited := map[*smt.Term]bool{}
	var listRefs, mapRefs, msgRefs, optRefs []*smt.Term
	var collect func(*smt.Term)
	collect = func(e *smt.Term) {
		if visited[e] {
			return
		}
		visited[e] = true
		switch e.Sort {
		case t.ts.listRefSort:
			listRefs = append(listRefs, e)
		case t.ts.mapRefSort:
			mapRefs = append(mapRefs, e)
		case t.ts.messageRefSort:
			msgRefs = append(msgRefs, e)
		}
		if e.IsApp() && t.ts.isOptionalRefAccessor(e) {
			optRefs = append(optRefs, e)
		}
		if e.IsApp() {
			for _, arg := range e.Args {
				collect(arg)
			}
		}
	}
	for _, k := range append([]*smt.Term(nil), t.x.constraints...) {
		collect(k)
	}
	collect(res.z3)
	for _, ax := range extensionalityAxioms(t.ts, listRefs, mapRefs, msgRefs) {
		t.x.addConstraint(ax)
	}
	// A present optional holds a CEL value, even when the optional is held by a
	// dyn, and is the optional of that value.
	for _, r := range optRefs {
		isPresent := t.c.MkAnd(t.ts.IsOptional(r.Args[0]), t.ts.OptHasValue(r))
		value := t.ts.GetOptionalValue(r)
		t.x.constrainValidValue(isPresent, value)
		t.x.addConstraint(t.c.MkImplies(isPresent, t.c.MkEq(t.c.MkApp(t.ts.OptionalOfRefFunc(), value), r)))
	}
	return res
}

const blockIndexPrefix = "@index"

// extractBlock recognizes cel.@block([e0, e1, ...], result).
func extractBlock(e ast.Expr) ([]ast.Expr, ast.Expr, bool) {
	if e.Kind() != ast.CallKind || e.AsCall().FunctionName() != "cel.@block" {
		return nil, nil, false
	}
	args := e.AsCall().Args()
	if len(args) != 2 || args[0].Kind() != ast.ListKind {
		return nil, nil, false
	}
	return args[0].AsList().Elements(), args[1], true
}

func (t *astTranslator) translateBlock(bound []ast.Expr, i int, result ast.Expr, a *ast.AST) tv {
	if i >= len(bound) {
		return t.translateExpr(result, a)
	}
	sub := t.translateExpr(bound[i], a)
	return withScope(t.x, blockIndexPrefix+strconv.Itoa(i), sub, func() tv {
		return t.translateBlock(bound, i+1, result, a)
	})
}

func (t *astTranslator) translateExpr(e ast.Expr, a *ast.AST) tv {
	switch e.Kind() {
	case ast.LiteralKind:
		return t.translateConstant(e, e.AsLiteral())
	case ast.IdentKind:
		return t.translateIdent(e, a)
	case ast.SelectKind:
		if name, ok := qualifiedIdent(a, e); ok {
			return t.translateNamedIdent(e, name, a)
		}
		return t.selects.translateSelect(e, a)
	case ast.CallKind:
		return t.translateCall(e, a)
	case ast.ListKind:
		return t.translateList(e, a)
	case ast.MapKind:
		return t.translateMap(e, a)
	case ast.StructKind:
		return t.structs.translateStruct(e, a)
	case ast.ComprehensionKind:
		return t.comps.translate(e, a)
	}
	panic("verifier: unsupported expression kind")
}

func (t *astTranslator) translateConstant(e ast.Expr, v ref.Val) tv {
	ts := t.ts
	var z *smt.Term
	switch val := v.(type) {
	case types.Bool:
		z = ts.MkBool(bool(val))
	case types.Int:
		z = ts.MkInt(int64(val))
	case types.Uint:
		z = ts.MkUint64(uint64(val))
	case types.Double:
		z = ts.MkDouble(float64(val))
	case types.String:
		z = ts.MkString(string(val))
	case types.Bytes:
		z = ts.MkBytes(string(val))
	case types.Null:
		z = ts.MkNull()
	default:
		panic("verifier: unsupported constant " + v.Type().TypeName())
	}
	return tv{z3: z, expr: e, approx: t.c.MkFalse()}
}

func (t *astTranslator) translateIdent(e ast.Expr, a *ast.AST) tv {
	if v := referenceValue(a, e); v != nil {
		return t.translateConstant(ast.NewExprFactory().NewLiteral(e.ID(), v), v)
	}
	return t.translateNamedIdent(e, identName(a, e), a)
}

func (t *astTranslator) translateNamedIdent(e ast.Expr, name string, a *ast.AST) tv {
	c, ts := t.c, t.ts
	typ := exprType(a, e)
	v := t.x.computeSymbolIfAbsent(name, func(n string) tv {
		// Nothing binds n, so if it's typed type(T), it names T (e.g. `int`).
		if typ.Kind() == types.TypeKind && len(typ.Parameters()) > 0 {
			if p := typ.Parameters()[0]; p.Kind() != types.DynKind || n == "type" {
				name := p.TypeName()
				if p.Kind() == types.DynKind {
					name = "type"
				}
				return tv{z3: ts.MkType(name), approx: c.MkFalse()}
			}
		}
		z := c.MkConst(n, ts.celValueSort)
		t.x.addInputVariable(z, typ)
		// Variables at rest are never errors.
		t.x.addConstraint(c.MkNot(ts.IsError(z)))
		// Keep the disjunction so nested time bounds on top-level variables don't slow the solver.
		tc := c.MkOr(ts.IsErrorOrUnknown(z), t.tcg.forTypeBounded(z, typ, true))
		if t.unknownIdents[n] {
			t.x.addConstraint(c.MkOr(ts.IsUnknown(z), tc))
		} else {
			t.x.addConstraint(c.MkNot(ts.IsUnknown(z)))
			t.x.addConstraint(tc)
		}
		return tv{z3: z, approx: c.MkFalse()}
	})
	return v.withZ3Expr(v.z3, e)
}

func (t *astTranslator) translateList(e ast.Expr, a *ast.AST) tv {
	c, ts := t.c, t.ts
	l := e.AsList()
	var elems []tv
	seq := c.MkEmptySeq(c.SeqSort(ts.celValueSort))
	var values []*smt.Term
	for i, el := range l.Elements() {
		v := t.translateExpr(el, a)
		if l.IsOptional(int32(i)) {
			checked := ts.WithRuntimeError(v.z3, c.MkNot(ts.IsOptional(v.z3)))
			v = v.withZ3Expr(checked, el)
			ref := ts.GetOptionalRef(v.z3)
			value := ts.GetOptionalValue(ref)
			seq = c.MkITE(ts.OptHasValue(ref), ts.MkConcatSafe(seq, c.MkUnit(value)), seq)
			values = append(values, value)
		} else {
			seq = ts.MkConcatSafe(seq, c.MkUnit(v.z3))
			values = append(values, v.z3)
		}
		elems = append(elems, v)
	}
	ref, ok := t.listLiterals[seq]
	if !ok {
		ref = ts.MkListRefConst("!listRef_")
		t.x.addConstraint(c.MkEq(ts.GetSeq(ref), seq))
		t.x.propagateTruncatedTypeConstraint(ts.WrapList(ref), values)
		t.listLiterals[seq] = ref
	}
	return propagateStrictExpr(ts, ts.WrapList(ref), e, elems)
}

func (t *astTranslator) translateMap(e ast.Expr, a *ast.AST) tv {
	c, ts := t.c, t.ts
	m := e.AsMap()
	ts.recordMapLiteralSize(len(m.Entries()))
	ref := ts.MkMapRefConst("!mapRef_")
	values := c.MkConstArray(ts.celValueSort, ts.MkUnknown())
	presence := c.MkConstArray(ts.celValueSort, c.MkFalse())
	keys := c.MkEmptySeq(c.SeqSort(ts.celValueSort))
	var elems []tv
	var vals []*smt.Term
	var invalid []*smt.Term
	var soFarKeys []*smt.Term
	soFar := map[*smt.Term]*smt.Term{}
	for _, en := range m.Entries() {
		me := en.AsMapEntry()
		kv := t.translateExpr(me.Key(), a)
		key := kv.z3
		elems = append(elems, kv)
		invalid = append(invalid, c.MkNot(c.MkOr(ts.IsString(key), ts.IsInt(key), ts.IsUint(key), ts.IsBool(key))))
		for _, ek := range ts.equalKeys(key) {
			for _, earlier := range soFarKeys {
				repeats := c.MkAnd(soFar[earlier], ek.Cond, c.MkEq(earlier, ek.Key))
				if !c.Simplify(repeats).IsFalse() {
					invalid = append(invalid, repeats)
				}
			}
		}
		vv := t.translateExpr(me.Value(), a)
		value := vv.z3
		final := value
		finalPresence := c.MkTrue()
		if me.IsOptional() {
			checked := ts.WithRuntimeError(value, c.MkNot(ts.IsOptional(value)))
			vv = vv.withZ3Expr(checked, me.Value())
			oref := ts.GetOptionalRef(checked)
			finalPresence = ts.OptHasValue(oref)
			final = ts.GetOptionalValue(oref)
		}
		elems = append(elems, vv)
		vals = append(vals, final)
		if prev, ok := soFar[key]; ok {
			soFar[key] = c.MkOr(prev, finalPresence)
		} else {
			soFar[key] = finalPresence
			soFarKeys = append(soFarKeys, key)
		}
		alreadyPresent := c.MkSelect(presence, key)
		shouldInsert := c.MkAnd(c.MkNot(alreadyPresent), finalPresence)
		keys = c.MkITE(shouldInsert, ts.MkConcatSafe(keys, c.MkUnit(key)), keys)
		values = c.MkITE(finalPresence, c.MkStore(values, key, final), values)
		presence = c.MkITE(finalPresence, c.MkStore(presence, key, c.MkTrue()), presence)
	}
	t.x.addConstraint(c.MkEq(ts.GetMapValues(ref), values))
	t.x.addConstraint(c.MkEq(ts.GetMapPresence(ref), presence))
	t.x.addConstraint(c.MkEq(ts.GetMapKeys(ref), keys))
	res := ts.WithRuntimeError(ts.WrapMap(ref), MkOrFlattened(c, invalid...))
	t.x.propagateTruncatedTypeConstraint(res, vals)
	return propagateStrictExpr(ts, res, e, elems)
}

func (t *astTranslator) translateCall(e ast.Expr, a *ast.AST) tv {
	c, ts := t.c, t.ts
	call := e.AsCall()
	fn := call.FunctionName()
	if fn == operators.OptSelect {
		if call.IsMemberFunction() || len(call.Args()) != 2 || call.Args()[1].Kind() != ast.LiteralKind {
			panic("malformed AST: operator _?._ expects an operand and a field name")
		}
		if _, ok := call.Args()[1].AsLiteral().(types.String); !ok {
			panic("malformed AST: operator _?._ expects an operand and a field name")
		}
		return t.selects.translateSelect(e, a)
	}
	var args []tv
	if call.IsMemberFunction() {
		args = append(args, t.translateExpr(call.Target(), a))
	}
	for _, arg := range call.Args() {
		args = append(args, t.translateExpr(arg, a))
	}
	if res, ok := t.ops.translateFunctionCall(fn, args, e, a); ok {
		if mayEmbedArgs(fn, exprType(a, e)) {
			zs := make([]*smt.Term, len(args))
			for i, arg := range args {
				zs[i] = arg.z3
			}
			t.x.propagateTruncatedTypeConstraint(res.z3, zs)
		}
		return res.withZ3Expr(res.z3, e)
	}
	// Uninterpreted function.
	sorts := make([]*smt.Sort, len(args))
	zs := make([]*smt.Term, len(args))
	for i, arg := range args {
		sorts[i] = ts.celValueSort
		zs[i] = arg.z3
	}
	f := ts.InternFuncDecl(uninterpretedFunctionSymbol(e, a), sorts, ts.celValueSort)
	res := c.MkApp(f, zs...)
	t.x.addConstraint(c.MkNot(ts.IsUnknown(res)))
	// The solver picks the result freely, so a model depending on it is never exact.
	result := propagateStrict(ts, fn, res, e, t.x.recordCallApproximation(fn, c.MkTrue()), args)
	notError := c.MkNot(ts.IsError(res))
	for _, id := range overloadIDs(a, e) {
		if fallibleTimeOverloads[id] {
			notError = c.MkTrue()
		}
	}
	t.x.addConstraint(MkOrFlattened(c, result.mayHaveUnverifiedEntry(c),
		MkAndFlattened(c, notError, t.tcg.createTypeConstraint(res, e, a))))
	return result
}

var overloadIDEscaper = strings.NewReplacer(`\`, `\\`, `|`, `\|`)

// uninterpretedFunctionSymbol names an uninterpreted call by its sorted candidate overloads.
func uninterpretedFunctionSymbol(e ast.Expr, a *ast.AST) string {
	var ids []string
	if r, ok := a.ReferenceMap()[e.ID()]; ok && r != nil {
		ids = append(ids, r.OverloadIDs...)
	}
	sort.Strings(ids)
	ids = dedupe(ids)
	for i, id := range ids { // so that a|b isn't taken for a and b
		ids[i] = overloadIDEscaper.Replace(id)
	}
	return "!fn_" + strings.Join(ids, "|")
}

func dedupe(s []string) []string {
	var out []string
	for i, x := range s {
		if i == 0 || x != s[i-1] {
			out = append(out, x)
		}
	}
	return out
}

// mayEmbedArgs reports whether a call may build a container embedding its args.
func mayEmbedArgs(fn string, result *types.Type) bool {
	return (!isStaticallyKnown(result) || (len(result.Parameters()) > 0 && result.Kind() != types.TypeKind)) &&
		fn != operators.Index && fn != operators.Conditional
}
