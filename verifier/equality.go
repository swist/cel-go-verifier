package verifier

import (
	"fmt"
	"strconv"

	"cel.dev/cel-go/common/ast"
	"cel.dev/cel-go/common/operators"
	"cel.dev/cel-go/common/types"

	"github.com/swist/cel-go-verifier/smt"
)

// valueModel is the CEL semantics of one kind of value.
type valueModel interface {
	hasKind(t *types.Type) bool
	is(v *smt.Term) *smt.Term
	// equal is CEL equality of a and b, read only where both are of this
	// kind. Approximations may be added to taints unguarded by kind.
	equal(a, b tv, x *ast.AST, taints *[]*smt.Term, eq *celEquality) *smt.Term
}

// celEquality is CEL equality, dispatched to the model of each kind of value compared.
type celEquality struct {
	c           *smt.Context
	ts          *TypeSystem
	x           *translationContext
	unrollLimit int
	numeric     *numericModel
	list        *listModel
	// Kinds compared by more than their terms, in order of precedence.
	containers []valueModel
}

func newCelEquality(x *translationContext) *celEquality {
	e := &celEquality{c: x.c, ts: x.ts, x: x, unrollLimit: x.unrollLimit}
	e.numeric = &numericModel{c: x.c, ts: x.ts, x: x}
	e.list = &listModel{c: x.c, ts: x.ts, x: x}
	e.containers = []valueModel{e.list, &mapModel{c: x.c, ts: x.ts, x: x}, &optionalModel{c: x.c, ts: x.ts, x: x}}
	return e
}

// translate is CEL equality. Values read out of lists and maps that aren't
// literals (shallow) compare numbers numerically, but ints and doubles
// approximately, and lists, maps, messages and optionals approximately
// (performance only).
func (e *celEquality) translate(a0, a1 tv, x *ast.AST, isEquals, shallow bool) tv {
	c, ts := e.c, e.ts
	z0, z1 := a0.z3, a1.z3
	t0, t1 := a0.staticType(x), a1.staticType(x)
	var equality *smt.Term
	var taints []*smt.Term
	if !shallow {
		taints = append(taints, e.mayObserveTruncatedTypeConstraint(x, a0, a1))
	}
	if e.numeric.hasKind(t0) && e.numeric.hasKind(t1) {
		equality = e.numeric.equal(a0, a1, x, &taints, e)
	} else {
		var structuralEq *smt.Term
		if shallow {
			structuralEq = e.approximateEqualityWhere(
				e.x.recordApproximation("comparisons of lists, maps, messages or optionals read out of lists and maps",
					e.bothContainers(z0, z1, c.MkAnd(ts.IsMessage(z0), ts.IsMessage(z1)))),
				z0, z1, c.MkEq(z0, z1), &taints)
		} else {
			// Lists, maps and optionals compare by CEL equality, unless their
			// guaranteed types make it their terms'.
			structuralEq = ts.StructuralEquality(z0, z1)
			if isExactEquality(e.x.guaranteedTypeOf(a0, x), e.x.guaranteedTypeOf(a1, x)) {
				ts.requireCanonicalMapValues()
			} else {
				var model valueModel
				for _, m := range e.containers {
					if m.hasKind(t0) || m.hasKind(t1) {
						model = m
						break
					}
				}
				if model != nil {
					structuralEq = c.MkITE(e.both(model, z0, z1), model.equal(a0, a1, x, &taints, e), structuralEq)
				} else {
					ts.requireCanonicalMapValues()
					if !isStaticallyKnown(t0) && !isStaticallyKnown(t1) {
						// Performance only: a side with a known type isn't a list, map or optional here.
						structuralEq = e.approximateEqualityWhere(
							e.x.recordApproximation("comparisons of lists, maps or optionals typed dyn", e.bothContainers(z0, z1)),
							z0, z1, structuralEq, &taints)
					}
				}
			}
		}
		equality = c.MkITE(e.both(e.numeric, z0, z1), e.numeric.equalApprox(a0, a1, x, &taints, e, shallow), structuralEq)
	}
	op, res := operators.Equals, equality
	if !isEquals {
		op, res = operators.NotEquals, c.MkNot(equality)
	}
	return propagateStrict(ts, op, ts.WrapBool(res), nil, c.MkFalse(), []tv{a0, a1}).
		withApproximation(c, MkOrFlattened(c, taints...))
}

// listMembership is `in` on a list: each element compared with lhs by CEL
// equality, unrolled over a literal's elements or else up to the unroll
// limit, past which a match is approximate.
func (e *celEquality) listMembership(lhs, list tv, x *ast.AST, taints *[]*smt.Term) *smt.Term {
	c, ts := e.c, e.ts
	isLiteral := isFixedLengthListLiteral(list)
	shallow := !isLiteral && !(lhs.expr != nil && isContainerLiteral(lhs.expr))
	seq := ts.GetSeq(ts.GetListRef(list.z3))
	length := c.MkLength(seq)
	var matches []*smt.Term
	size := e.unrollLimit
	if isLiteral {
		size = len(list.expr.AsList().Elements())
	}
	for i := 0; i < size; i++ {
		inBounds := c.MkLt(c.MkInt(int64(i)), length)
		// The runtime compares each element with lhs, in that order.
		eq := e.translate(e.list.element(list, seq, i, isLiteral, x), lhs, x, true, shallow)
		matches = append(matches, c.MkAnd(inBounds, ts.isTrue(eq.z3)))
		*taints = append(*taints, c.MkAnd(inBounds, eq.approx))
	}
	found := MkOrFlattened(c, matches...)
	if isLiteral {
		return found
	}
	elemType := types.DynType
	if lt := e.x.guaranteedTypeOf(list, x); lt.Kind() == types.ListKind {
		elemType = listElemType(lt)
	}
	return e.approximateWhere(
		e.x.recordUnrollLimitApproximation(MkAndFlattened(c,
			c.MkGt(length, c.MkInt(int64(e.unrollLimit))), c.MkNot(found), e.mayEqualElement(lhs.z3, elemType))),
		e.uninterpreted("!approxIn", lhs.z3, list.z3), found, taints)
}

// mayEqualElement is whether lhs may equal an element of elemType: a number
// only across numeric types, and a list only another list (anything else
// conservatively).
func (e *celEquality) mayEqualElement(lhs *smt.Term, elemType *types.Type) *smt.Term {
	if e.numeric.hasKind(elemType) {
		return e.numeric.is(lhs)
	}
	if e.list.hasKind(elemType) {
		return e.list.is(lhs)
	}
	return e.c.MkTrue()
}

func (e *celEquality) both(m valueModel, z0, z1 *smt.Term) *smt.Term {
	return e.c.MkAnd(m.is(z0), m.is(z1))
}

// bothContainers is a flat disjunction, so that no recorded approximation is
// a subterm of another.
func (e *celEquality) bothContainers(z0, z1 *smt.Term, others ...*smt.Term) *smt.Term {
	var ds []*smt.Term
	for _, m := range e.containers {
		ds = append(ds, e.both(m, z0, z1))
	}
	return e.c.MkOr(append(ds, others...)...)
}

// approximateWhere: where approximation holds the verifier doesn't model the
// result, so it's the given uninterpreted relation there.
func (e *celEquality) approximateWhere(approximation, relation, exact *smt.Term, taints *[]*smt.Term) *smt.Term {
	*taints = append(*taints, approximation)
	return e.c.MkITE(approximation, relation, exact)
}

func (e *celEquality) uninterpreted(name string, z0, z1 *smt.Term) *smt.Term {
	s := e.ts.celValueSort
	return e.c.MkApp(e.ts.InternFuncDecl(name, []*smt.Sort{s, s}, e.c.BoolSort()), z0, z1)
}

// approximateEqualityWhere is approximateWhere for CEL equality, which is symmetric.
func (e *celEquality) approximateEqualityWhere(approximation, z0, z1, exact *smt.Term, taints *[]*smt.Term) *smt.Term {
	// Ordered by term id so that x == y and y == x share one application.
	if z0.ID() > z1.ID() {
		z0, z1 = z1, z0
	}
	return e.approximateWhere(approximation, e.uninterpreted("!approxEq", z0, z1), exact, taints)
}

// truncatedFieldRuleTaint taints a comparison against a container literal
// longer than the unroll limit when either side has truncated selected-field rules.
func (e *celEquality) truncatedFieldRuleTaint(a, b tv, literalSize int) *smt.Term {
	if literalSize <= e.unrollLimit {
		return e.c.MkFalse()
	}
	return e.x.recordUnrollLimitApproximation(e.c.MkOr(e.ts.hasTruncatedFieldRule(a.z3), e.ts.hasTruncatedFieldRule(b.z3)))
}

// approximatePastUnrollLimit: lists and maps compared up to the unroll limit may differ past it.
func (e *celEquality) approximatePastUnrollLimit(length, z0, z1 *smt.Term, taints *[]*smt.Term) *smt.Term {
	return e.approximateEqualityWhere(
		e.x.recordUnrollLimitApproximation(e.c.MkGt(length, e.c.MkInt(int64(e.unrollLimit)))),
		z0, z1, e.c.MkTrue(), taints)
}

// mayObserveTruncatedTypeConstraint is whether observing a and b together may
// expose a value beyond a truncated type constraint in either. Type
// constraints at the point of observation rule this out only if both have a
// concrete static type (unlike e.g. dyn(int_list)).
func (e *celEquality) mayObserveTruncatedTypeConstraint(x *ast.AST, a, b tv) *smt.Term {
	c := e.c
	if isConcrete(a.staticType(x)) && isConcrete(b.staticType(x)) {
		return c.MkFalse()
	}
	return e.x.recordUnrollLimitApproximation(MkAndFlattened(c,
		e.x.anyTruncatedTypeConstraintTerm(),
		MkOrFlattened(c, e.ts.hasTruncatedTypeConstraint(a.z3), e.ts.hasTruncatedTypeConstraint(b.z3))))
}

// isExactEquality is whether values of these types are equal exactly when their terms are.
func isExactEquality(t0, t1 *types.Type) bool {
	return typeEquals(t0, t1) && hasStructuralEquality(t0)
}

// numericModel: ints, uints and doubles, which compare numerically across kinds.
type numericModel struct {
	c  *smt.Context
	ts *TypeSystem
	x  *translationContext
}

// hasKind excludes wrappers, whose kind is their value's but which may also be null.
func (m *numericModel) hasKind(t *types.Type) bool {
	k := t.Kind()
	return !isNullable(t) && (k == types.IntKind || k == types.UintKind || k == types.DoubleKind)
}

func (m *numericModel) is(v *smt.Term) *smt.Term {
	return m.c.MkOr(m.ts.IsInt(v), m.ts.IsUint(v), m.ts.IsDouble(v))
}

func (m *numericModel) equal(a, b tv, x *ast.AST, taints *[]*smt.Term, eq *celEquality) *smt.Term {
	return m.equalApprox(a, b, x, taints, eq, false)
}

// equalApprox is equal, but ints and doubles compare approximately if approximateIntDouble.
func (m *numericModel) equalApprox(a, b tv, x *ast.AST, taints *[]*smt.Term, eq *celEquality, approximateIntDouble bool) *smt.Term {
	if a.isNumericConstant() {
		return m.equalWithConstant(b.z3, a, b.staticType(x))
	} else if b.isNumericConstant() {
		return m.equalWithConstant(a.z3, b, a.staticType(x))
	}
	t0 := a.staticType(x)
	if isStaticallyKnown(t0) && t0.Kind() == b.staticType(x).Kind() {
		return m.equalSameKind(a.z3, t0, b.z3)
	}
	return m.equalDynamic(a.z3, b.z3, taints, eq, approximateIntDouble)
}

type intRange struct{ min, max string }

func (m *numericModel) equalWithConstant(sym *smt.Term, lit tv, symType *types.Type) *smt.Term {
	c, ts := m.c, m.ts
	var ir, ur *intRange
	var dv float64
	switch v := lit.constant().Value().(type) {
	case int64:
		s := strconv.FormatInt(v, 10)
		ir = &intRange{s, s}
		if v >= 0 {
			ur = &intRange{s, s}
		}
		dv = float64(v)
	case uint64:
		if int64(v) >= 0 {
			s := strconv.FormatInt(int64(v), 10)
			ir = &intRange{s, s}
		}
		s := strconv.FormatUint(v, 10)
		ur = &intRange{s, s}
		dv = float64(v)
	case float64:
		dv = v
		ir = matchingIntRange(v)
		ur = matchingUintRange(v)
	default:
		panic(fmt.Sprintf("verifier: unexpected numeric constant %v", v))
	}
	switch symType.Kind() {
	case types.IntKind:
		return m.inRange(ir, ts.GetInt(sym))
	case types.UintKind:
		return m.inRange(ur, ts.GetUint(sym))
	case types.DoubleKind:
		return c.MkFPEq(ts.GetDouble(sym), ts.MkFpDouble(dv))
	}
	return NewSwitch(c).
		Case(ts.IsInt(sym), m.inRange(ir, ts.GetInt(sym))).
		Case(ts.IsUint(sym), m.inRange(ur, ts.GetUint(sym))).
		Case(ts.IsDouble(sym), c.MkFPEq(ts.GetDouble(sym), ts.MkFpDouble(dv))).
		Build(c.MkFalse())
}

func (m *numericModel) inRange(r *intRange, v *smt.Term) *smt.Term {
	c := m.c
	if r == nil {
		return c.MkFalse()
	}
	return c.MkAnd(c.MkGe(v, c.MkIntString(r.min)), c.MkLe(v, c.MkIntString(r.max)))
}

func (m *numericModel) equalSameKind(z0 *smt.Term, t0 *types.Type, z1 *smt.Term) *smt.Term {
	c, ts := m.c, m.ts
	switch t0.Kind() {
	case types.IntKind:
		return c.MkEq(ts.GetInt(z0), ts.GetInt(z1))
	case types.UintKind:
		return c.MkEq(ts.GetUint(z0), ts.GetUint(z1))
	case types.DoubleKind:
		return c.MkFPEq(ts.GetDouble(z0), ts.GetDouble(z1))
	}
	return c.MkFalse()
}

func (m *numericModel) equalDynamic(z0, z1 *smt.Term, taints *[]*smt.Term, eq *celEquality, approximateIntDouble bool) *smt.Term {
	c, ts := m.c, m.ts
	isIU0 := c.MkOr(ts.IsInt(z0), ts.IsUint(z0))
	isIU1 := c.MkOr(ts.IsInt(z1), ts.IsUint(z1))
	bothIU := c.MkAnd(isIU0, isIU1)
	v0, v1 := m.guardedInt(z0), m.guardedInt(z1)
	bothDouble := c.MkAnd(ts.IsDouble(z0), ts.IsDouble(z1))
	iuAndDouble := c.MkAnd(isIU0, ts.IsDouble(z1))
	doubleAndIU := c.MkAnd(ts.IsDouble(z0), isIU1)
	sw := NewSwitch(c).
		Case(bothIU, c.MkEq(v0, v1)).
		Case(bothDouble, c.MkFPEq(ts.GetDouble(z0), ts.GetDouble(z1)))
	if approximateIntDouble {
		return eq.approximateEqualityWhere(
			m.x.recordApproximation("comparisons of ints with doubles read out of lists and maps", c.MkOr(iuAndDouble, doubleAndIU)),
			z0, z1, sw.Build(c.MkFalse()), taints)
	}
	return sw.
		Case(iuAndDouble, ts.intEqDouble(v0, m.guardedDouble(z1))).
		Case(doubleAndIU, ts.intEqDouble(v1, m.guardedDouble(z0))).
		Build(c.MkFalse())
}

// guardedInt is an int or uint's value, else 0: reading a uint out of a
// double makes the solver incomplete.
func (m *numericModel) guardedInt(z *smt.Term) *smt.Term {
	c, ts := m.c, m.ts
	return c.MkITE(ts.IsInt(z), ts.GetInt(z), c.MkITE(ts.IsUint(z), ts.GetUint(z), c.MkInt(0)))
}

// guardedDouble is a double's value, else 0.0, which the int/double comparisons never need.
func (m *numericModel) guardedDouble(z *smt.Term) *smt.Term {
	return m.c.MkITE(m.ts.IsDouble(z), m.ts.GetDouble(z), m.ts.MkFpDouble(0.0))
}

// listModel: lists, which compare element-wise.
type listModel struct {
	c  *smt.Context
	ts *TypeSystem
	x  *translationContext
}

func (m *listModel) hasKind(t *types.Type) bool { return t.Kind() == types.ListKind }
func (m *listModel) is(v *smt.Term) *smt.Term   { return m.ts.IsList(v) }

func (m *listModel) equal(a, b tv, x *ast.AST, taints *[]*smt.Term, eq *celEquality) *smt.Term {
	c, ts := m.c, m.ts
	isLitA, isLitB := isFixedLengthListLiteral(a), isFixedLengthListLiteral(b)
	isLiteral := isLitA || isLitB
	seq0 := ts.GetSeq(ts.GetListRef(a.z3))
	seq1 := ts.GetSeq(ts.GetListRef(b.z3))
	length := c.MkLength(seq0)
	eqs := []*smt.Term{c.MkEq(length, c.MkLength(seq1))}
	size := m.x.unrollLimit
	if isLiteral {
		lit := b
		if isLitA {
			lit = a
		}
		size = len(lit.expr.AsList().Elements())
	}
	if !isLiteral {
		eqs = append(eqs, eq.approximatePastUnrollLimit(length, a.z3, b.z3, taints))
	} else {
		*taints = append(*taints, eq.truncatedFieldRuleTaint(a, b, size))
	}
	for i := 0; i < size; i++ {
		ea := m.element(a, seq0, i, isLitA, x)
		eb := m.element(b, seq1, i, isLitB, x)
		ee := eq.translate(ea, eb, x, true, !isLiteral)
		inBounds := c.MkLt(c.MkInt(int64(i)), length)
		eqs = append(eqs, c.MkImplies(inBounds, ts.isTrue(ee.z3)))
		*taints = append(*taints, c.MkAnd(inBounds, ee.approx))
	}
	return MkAndFlattened(c, eqs...)
}

// isFixedLengthListLiteral: a literal with optional elements has as many
// elements as are present, so no fixed length.
func isFixedLengthListLiteral(l tv) bool {
	return l.isLiteral(ast.ListKind) && len(l.expr.AsList().OptionalIndices()) == 0
}

// element is element i of list, typed by the literal's element if list is a literal.
func (m *listModel) element(list tv, seq *smt.Term, i int, isLiteral bool, x *ast.AST) tv {
	c, ts := m.c, m.ts
	elem := c.MkNth(seq, c.MkInt(int64(i)))
	// A literal's elements are already CEL values (performance only).
	if !isLiteral {
		inBounds := c.MkLt(c.MkInt(int64(i)), c.MkLength(seq))
		m.x.constrainValidValue(c.MkAnd(ts.IsList(list.z3), inBounds), elem)
		lt := m.x.guaranteedTypeOf(list, x)
		// Type constraints are only unrolled up to the limit.
		if i >= m.x.unrollLimit && lt.Kind() == types.ListKind {
			m.x.addConstraint(c.MkImplies(inBounds, m.x.tcg.forType(elem, listElemType(lt))))
		}
	}
	var e ast.Expr
	if isLiteral {
		e = list.listElementAt(i)
	}
	return list.withZ3Expr(elem, e)
}

// mapModel: maps, which compare by their keys and the values at them.
type mapModel struct {
	c  *smt.Context
	ts *TypeSystem
	x  *translationContext
}

func (m *mapModel) hasKind(t *types.Type) bool { return t.Kind() == types.MapKind }
func (m *mapModel) is(v *smt.Term) *smt.Term   { return m.ts.IsMap(v) }

func (m *mapModel) equal(a, b tv, x *ast.AST, taints *[]*smt.Term, eq *celEquality) *smt.Term {
	ta := a.staticType(x)
	if isExactEquality(ta, b.staticType(x)) && hasScalarValues(ta) && (a.isLiteral(ast.MapKind) || b.isLiteral(ast.MapKind)) {
		return m.equalAtLiteralKeys(a, b, taints, eq)
	}
	return m.unrolledEqual(a, b, x, taints, eq)
}

func hasScalarValues(t *types.Type) bool {
	k := mapValueType(t).Kind()
	return k != types.ListKind && k != types.MapKind
}

// unrolledEqual is unrolled over a map literal's keys, or else a's up to the
// unroll limit: the other map has as many keys, and an equal key and value for each.
func (m *mapModel) unrolledEqual(a, b tv, x *ast.AST, taints *[]*smt.Term, eq *celEquality) *smt.Term {
	c, ts := m.c, m.ts
	isLiteral := a.isLiteral(ast.MapKind) || b.isLiteral(ast.MapKind)
	// Prefer a literal whose values are list or map literals, which compare element-wise.
	isMapA := !b.isLiteral(ast.MapKind) || (a.isLiteral(ast.MapKind) && !hasContainerLiteralValue(b))
	mp, otherMap := b, a
	if isMapA {
		mp, otherMap = a, b
	}
	other := otherMap.z3
	isOtherMap := ts.IsMap(other)
	mapRef := ts.GetMapRef(mp.z3)
	keys := ts.GetMapKeys(mapRef)
	values := ts.GetMapValues(mapRef)
	length := c.MkLength(keys)
	otherRef := ts.GetMapRef(other)
	otherKeys := ts.GetMapKeys(otherRef)
	eqs := []*smt.Term{c.MkEq(length, c.MkLength(otherKeys))}
	var entries []ast.EntryExpr
	if isLiteral {
		entries = mp.expr.AsMap().Entries()
	}
	// The keys are in entry order unless an optional entry is absent (repeated keys are errors).
	inEntryOrder := isLiteral
	for _, en := range entries {
		if en.AsMapEntry().IsOptional() {
			inEntryOrder = false
		}
	}
	size := m.x.unrollLimit
	if isLiteral {
		size = len(entries)
	}
	if !isLiteral {
		eqs = append(eqs, eq.approximatePastUnrollLimit(length, mp.z3, other, taints))
		// A map that isn't a literal or of a declared map type isn't otherwise
		// known to be well-formed (distinct keys matching its presence, valid
		// keys and values).
		for _, operand := range []tv{a, b} {
			if m.x.guaranteedTypeOf(operand, x).Kind() != types.MapKind {
				m.x.addConstraint(c.MkImplies(ts.IsMap(operand.z3),
					m.x.tcg.forType(operand.z3, types.NewMapType(types.DynType, types.DynType))))
			}
		}
	} else {
		*taints = append(*taints, eq.truncatedFieldRuleTaint(a, b, len(entries)))
	}
	for i := 0; i < size; i++ {
		inBounds := c.MkLt(c.MkInt(int64(i)), length)
		key := c.Simplify(c.MkNth(keys, c.MkInt(int64(i))))
		equalKeys := ts.equalKeys(key)
		hasKey := ts.hasEqualKey(other, equalKeys)
		otherValue := ts.valueAtEqualKey(other, equalKeys)
		m.x.constrainValidValue(c.MkAnd(isOtherMap, inBounds, hasKey), otherValue)
		var valueExpr ast.Expr
		if inEntryOrder {
			valueExpr = entries[i].AsMapEntry().Value()
		}
		ve := eq.translate(mp.withZ3Expr(c.MkSelect(values, key), valueExpr), otherMap.withZ3Expr(otherValue, nil), x, true, !isLiteral)
		*taints = append(*taints, c.MkAnd(inBounds, ve.approx))
		eqs = append(eqs, c.MkImplies(inBounds, c.MkAnd(hasKey, ts.isTrue(ve.z3))))
	}
	if isLiteral {
		// The other map's keys are exactly the present ones, so each equals a
		// literal key: as many as the literal's, which are all present.
		presence := c.MkConstArray(ts.celValueSort, c.MkFalse())
		for j := range entries {
			otherKey := c.MkNth(otherKeys, c.MkInt(int64(j)))
			presence = c.MkITE(c.MkLt(c.MkInt(int64(j)), length), c.MkStore(presence, otherKey, c.MkTrue()), presence)
		}
		eqs = append(eqs, c.MkEq(ts.GetMapPresence(otherRef), presence))
	}
	return MkAndFlattened(c, eqs...)
}

// hasContainerLiteralValue is whether a map literal has a list or map literal value.
func hasContainerLiteralValue(m tv) bool {
	for _, e := range m.expr.AsMap().Entries() {
		if isContainerLiteral(e.AsMapEntry().Value()) {
			return true
		}
	}
	return false
}

// equalAtLiteralKeys: maps whose keys and values compare by their terms are
// equal when they have the same keys, and the same values at the literal's
// keys (performance only).
func (m *mapModel) equalAtLiteralKeys(a, b tv, taints *[]*smt.Term, eq *celEquality) *smt.Term {
	c, ts := m.c, m.ts
	lit, oth := b, a
	if a.isLiteral(ast.MapKind) {
		lit, oth = a, b
	}
	litRef := ts.GetMapRef(lit.z3)
	otherRef := ts.GetMapRef(oth.z3)
	keys := ts.GetMapKeys(litRef)
	values := ts.GetMapValues(litRef)
	otherValues := ts.GetMapValues(otherRef)
	// Same size and same keys. Past the unroll limit, a map's presence isn't
	// tied to its keys, so matching presence alone doesn't rule out extra keys.
	eqs := []*smt.Term{
		c.MkEq(c.MkLength(keys), c.MkLength(ts.GetMapKeys(otherRef))),
		c.MkEq(ts.GetMapPresence(litRef), ts.GetMapPresence(otherRef)),
	}
	size := len(lit.expr.AsMap().Entries())
	*taints = append(*taints, eq.truncatedFieldRuleTaint(a, b, size))
	for i := 0; i < size; i++ {
		key := c.MkNth(keys, c.MkInt(int64(i)))
		eqs = append(eqs, c.MkImplies(c.MkLt(c.MkInt(int64(i)), c.MkLength(keys)),
			ts.StructuralEquality(c.MkSelect(values, key), c.MkSelect(otherValues, key))))
	}
	return MkAndFlattened(c, eqs...)
}

// optionalModel: optionals, equal when both are empty or both hold CEL-equal values.
type optionalModel struct {
	c  *smt.Context
	ts *TypeSystem
	x  *translationContext
}

func (m *optionalModel) hasKind(t *types.Type) bool { return isOptionalType(t) }
func (m *optionalModel) is(v *smt.Term) *smt.Term   { return m.ts.IsOptional(v) }

func (m *optionalModel) equal(a, b tv, x *ast.AST, taints *[]*smt.Term, eq *celEquality) *smt.Term {
	c, ts := m.c, m.ts
	ref0, ref1 := ts.GetOptionalRef(a.z3), ts.GetOptionalRef(b.z3)
	hv0, hv1 := ts.OptHasValue(ref0), ts.OptHasValue(ref1)
	ve := eq.translate(m.value(a, ref0, x), m.value(b, ref1, x), x, true, false)
	*taints = append(*taints, c.MkAnd(c.MkAnd(m.is(a.z3), m.is(b.z3)), hv0, hv1, ve.approx))
	return c.MkAnd(c.MkEq(hv0, hv1), c.MkImplies(hv0, ts.isTrue(ve.z3)))
}

// value is opt's value, typed by its argument if opt is an `optional.of` call.
func (m *optionalModel) value(opt tv, ref *smt.Term, x *ast.AST) tv {
	var arg ast.Expr
	if opt.expr != nil {
		if r, ok := x.ReferenceMap()[opt.expr.ID()]; ok && len(r.OverloadIDs) == 1 && r.OverloadIDs[0] == "optional_of" {
			arg = opt.expr.AsCall().Args()[0]
		}
	}
	// A variable keeps its own term, so its declared type is still trusted.
	value := m.ts.GetOptionalValue(ref)
	if arg != nil && arg.Kind() == ast.IdentKind {
		if v, ok := m.x.lookupSymbol(arg.AsIdent()); ok {
			value = v.z3
		}
	}
	return tv{z3: value, expr: arg, approx: m.c.MkFalse(), unverified: opt.unverified}
}
