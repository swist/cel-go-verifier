package verifier

import (
	"cel.dev/cel-go/common/ast"
	"cel.dev/cel-go/common/types"

	"github.com/swist/cel-go-verifier/smt"
)

// typeConstraintGenerator restricts terms to the values of CEL types.
type typeConstraintGenerator struct {
	c                   *smt.Context
	ts                  *TypeSystem
	unrollLimit         int
	truncatedConditions []*smt.Term
}

func (g *typeConstraintGenerator) createTypeConstraint(v *smt.Term, e ast.Expr, a *ast.AST) *smt.Term {
	// Build the type constraint first, as cel-java does: Z3 orders terms by creation.
	tc := g.forTypeWith(v, exprType(a, e), false, g.c.MkTrue())
	return g.c.MkOr(g.ts.IsErrorOrUnknown(v), tc)
}

// forType returns whether v is a value of type t. Containers are constrained
// up to the unroll limit rather than with quantifiers.
func (g *typeConstraintGenerator) forType(v *smt.Term, t *types.Type) *smt.Term {
	return g.forTypeWith(v, t, false, g.c.MkTrue())
}

// forTypeBounded is forType, bounding timestamps and durations by CEL's range if boundTimes.
func (g *typeConstraintGenerator) forTypeBounded(v *smt.Term, t *types.Type, boundTimes bool) *smt.Term {
	return g.forTypeWith(v, t, boundTimes, g.c.MkTrue())
}

// forTypeGuarded is forType for a value that's only relevant when guard holds.
func (g *typeConstraintGenerator) forTypeGuarded(v *smt.Term, t *types.Type, guard *smt.Term) *smt.Term {
	return g.forTypeWith(v, t, false, guard)
}

// anyTruncatedTypeConstraint holds when a container type constraint was truncated.
func (g *typeConstraintGenerator) anyTruncatedTypeConstraint() *smt.Term {
	return MkOrFlattened(g.c, g.truncatedConditions...)
}

func hasTypeConstraint(t *types.Type) bool {
	return isStaticallyKnown(t) || t.Kind() == types.AnyKind
}

func (g *typeConstraintGenerator) forTypeWith(v *smt.Term, t *types.Type, boundTimes bool, guard *smt.Term) *smt.Term {
	c, ts := g.c, g.ts
	if isNullable(t) {
		return c.MkOr(ts.IsNull(v), g.forTypeWith(v, nullableTarget(t), boundTimes, guard))
	}
	if isOptionalType(t) {
		isOpt := ts.IsOptional(v)
		param := t.Parameters()[0]
		ref := ts.GetOptionalRef(v)
		hasValue := ts.OptHasValue(ref)
		optVal := ts.GetOptionalValue(ref)
		valConstraint := c.MkAnd(c.MkNot(ts.IsErrorOrUnknown(optVal)),
			g.forTypeWith(optVal, param, boundTimes, MkAndFlattened(c, guard, isOpt, hasValue)))
		return c.MkAnd(isOpt, c.MkImplies(hasValue, valConstraint))
	}
	switch {
	case isExactly(t, types.BoolType):
		return ts.IsBool(v)
	case isExactly(t, types.IntType):
		return c.MkAnd(ts.IsInt(v), c.MkNot(ts.CheckIntOverflow(ts.GetInt(v))))
	case isEnumType(t):
		return c.MkAnd(ts.IsInt(v), ts.inInt32Range(v))
	case isExactly(t, types.UintType):
		return c.MkAnd(ts.IsUint(v), c.MkNot(ts.CheckUintOverflow(ts.GetUint(v))))
	case isExactly(t, types.DoubleType):
		return c.MkAnd(ts.IsDouble(v),
			c.MkImplies(c.MkFPIsNaN(ts.GetDouble(v)), c.MkEq(v, ts.WrapDouble(ts.GetDouble(v)))))
	case isExactly(t, types.StringType):
		return ts.IsString(v)
	case isExactly(t, types.BytesType):
		return ts.IsBytes(v)
	case isExactly(t, types.TimestampType):
		return c.MkAnd(ts.IsTimestamp(v), ts.isValidTimestamp(v, boundTimes))
	case isExactly(t, types.DurationType):
		return c.MkAnd(ts.IsDuration(v), ts.isValidDuration(v, boundTimes))
	case t.Kind() == types.DynKind:
		return ts.isValidScalar(v, boundTimes, guard)
	case t.Kind() == types.AnyKind:
		return c.MkAnd(ts.isValidScalar(v, false, guard), c.MkNot(ts.IsType(v)), c.MkNot(ts.IsOptional(v)))
	case t.Kind() == types.ListKind:
		isList := ts.IsList(v)
		elemType := listElemType(t)
		seq := ts.GetSeq(ts.GetListRef(v))
		length := c.MkLength(seq)
		parts := []*smt.Term{isList}
		if hasTypeConstraint(elemType) {
			truncated := MkAndFlattened(c, guard, isList, c.MkGt(length, c.MkInt(int64(g.unrollLimit))))
			g.truncatedConditions = append(g.truncatedConditions, truncated)
			parts = append(parts, c.MkImplies(truncated, ts.hasTruncatedTypeConstraint(v)))
		}
		for i := 0; i < g.unrollLimit; i++ {
			idx := c.MkInt(int64(i))
			elem := c.MkNth(seq, idx)
			valid := c.MkLt(idx, length)
			parts = append(parts, c.MkImplies(valid, c.MkNot(ts.IsErrorOrUnknown(elem))))
			parts = append(parts, c.MkImplies(valid, g.forTypeWith(elem, elemType, boundTimes, MkAndFlattened(c, guard, isList, valid))))
		}
		return MkAndFlattened(c, parts...)
	case t.Kind() == types.MapKind:
		isMap := ts.IsMap(v)
		ts.registerMapValue(v, guard)
		keyType, valType := mapKeyType(t), mapValueType(t)
		ref := ts.GetMapRef(v)
		seq := ts.GetMapKeys(ref)
		length := c.MkLength(seq)
		values := ts.GetMapValues(ref)
		presence := ts.GetMapPresence(ref)
		parts := []*smt.Term{isMap, g.boundedMapBijection(presence, seq, length)}
		if hasTypeConstraint(keyType) || hasTypeConstraint(valType) {
			truncated := MkAndFlattened(c, guard, isMap, c.MkGt(length, c.MkInt(int64(g.unrollLimit))))
			g.truncatedConditions = append(g.truncatedConditions, truncated)
			parts = append(parts, c.MkImplies(truncated, ts.hasTruncatedTypeConstraint(v)))
		}
		for i := 0; i < g.unrollLimit; i++ {
			idx := c.MkInt(int64(i))
			key := c.MkNth(seq, idx)
			valid := c.MkLt(idx, length)
			parts = append(parts, c.MkImplies(valid, c.MkAnd(ts.IsPrimitiveKey(key), c.MkNot(ts.IsError(key)))))
			parts = append(parts, c.MkImplies(valid, g.forTypeWith(key, keyType, boundTimes, MkAndFlattened(c, guard, isMap, valid))))
			present := c.MkSelect(presence, key)
			validEntry := c.MkAnd(valid, present)
			val := c.MkSelect(values, key)
			parts = append(parts, c.MkImplies(validEntry, c.MkNot(ts.IsErrorOrUnknown(val))))
			parts = append(parts, c.MkImplies(validEntry, g.forTypeWith(val, valType, boundTimes, MkAndFlattened(c, guard, isMap, validEntry))))
		}
		return MkAndFlattened(c, parts...)
	case t.Kind() == types.TypeKind:
		return c.MkAnd(ts.IsType(v), ts.isValidScalar(v, false, guard))
	case t.Kind() == types.StructKind:
		k := c.MkAnd(ts.IsMessage(v), c.MkEq(ts.GetMsgTypeName(ts.GetMessageRef(v)), MkZ3String(c, t.TypeName())))
		if f, ok := ts.objectConstraints[t.TypeName()]; ok {
			k = c.MkAnd(k, f(ts, v))
		}
		return k
	case t.Kind() == types.OpaqueKind && !isOptionalType(t):
		k := ts.IsOpaque(v, t.TypeName())
		if f, ok := ts.objectConstraints[t.TypeName()]; ok {
			k = c.MkAnd(k, f(ts, v))
		}
		return k
	}
	return c.MkTrue()
}

func (g *typeConstraintGenerator) boundedMapBijection(presence, seq, length *smt.Term) *smt.Term {
	c, ts := g.c, g.ts
	var parts []*smt.Term
	for i := 0; i < g.unrollLimit; i++ {
		for j := i + 1; j < g.unrollLimit; j++ {
			validPair := c.MkLt(c.MkInt(int64(j)), length)
			notEqual := c.MkNot(c.MkEq(c.MkNth(seq, c.MkInt(int64(i))), c.MkNth(seq, c.MkInt(int64(j)))))
			parts = append(parts, c.MkImplies(validPair, notEqual))
		}
	}
	notTruncated := c.MkLe(length, c.MkInt(int64(g.unrollLimit)))
	seqMap := c.MkConstArray(ts.celValueSort, c.MkFalse())
	for i := 0; i < g.unrollLimit; i++ {
		seqMap = c.MkITE(c.MkLt(c.MkInt(int64(i)), length), c.MkStore(seqMap, c.MkNth(seq, c.MkInt(int64(i))), c.MkTrue()), seqMap)
	}
	parts = append(parts, c.MkImplies(notTruncated, c.MkEq(presence, seqMap)))
	return MkAndFlattened(c, parts...)
}
