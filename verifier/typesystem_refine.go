package verifier

import (
	"math"

	"github.com/swist/cel-go-verifier/smt"
)

// guardedTerms maps terms to the condition under which they're active, in
// order of first insertion, like Java's LinkedHashMap with merge(.., or).
type guardedTerms struct {
	keys   []*smt.Term
	guards map[*smt.Term]*smt.Term
}

func (g *guardedTerms) merge(c *smt.Context, k, guard *smt.Term) {
	if g.guards == nil {
		g.guards = map[*smt.Term]*smt.Term{}
	}
	if old, ok := g.guards[k]; ok {
		g.guards[k] = MkOrFlattened(c, old, guard)
		return
	}
	g.keys = append(g.keys, k)
	g.guards[k] = guard
}

// each calls f for every entry in insertion order; f returns whether to remove it.
func (g *guardedTerms) each(f func(k, guard *smt.Term) (remove bool, err error)) error {
	kept := g.keys[:0:0]
	var err error
	for i, k := range g.keys {
		if err != nil {
			kept = append(kept, g.keys[i:]...)
			break
		}
		var remove bool
		remove, err = f(k, g.guards[k])
		if remove {
			delete(g.guards, k)
			continue
		}
		kept = append(kept, k)
	}
	g.keys = kept
	return err
}

// isTrue holds when the CelValue is the bool true.
func (ts *TypeSystem) isTrue(v *smt.Term) *smt.Term {
	return ts.c.MkAnd(ts.IsBool(v), ts.UnwrapBool(v))
}

// MkType returns the CelValue for the type named name.
func (ts *TypeSystem) MkType(name string) *smt.Term { return ts.WrapType(ts.c.MkString(name)) }

// WrapType wraps a Z3 string type name into a CelValue type.
func (ts *TypeSystem) WrapType(name *smt.Term) *smt.Term { return ts.cons(ts.typeCons, name) }

// IsType tests whether a CelValue is a type.
func (ts *TypeSystem) IsType(v *smt.Term) *smt.Term { return ts.test(ts.typeCons, v) }

// GetType returns the name of a CelValue type.
func (ts *TypeSystem) GetType(v *smt.Term) *smt.Term { return ts.get(ts.typeCons, v) }

// isNonStructTypeName is whether typeName names a non-struct runtime type.
func (ts *TypeSystem) isNonStructTypeName(typeName string) *smt.Term {
	return ts.c.MkApp(ts.nonStructTypeNameFunc, ts.c.MkString(typeName))
}

func (ts *TypeSystem) hasValidStructTypeConstraint() bool { return ts.hasValidStructTypeConstr }

// isValidStructTypeName forbids a struct value from taking a non-struct runtime type name.
func (ts *TypeSystem) isValidStructTypeName(v *smt.Term) *smt.Term {
	ts.hasValidStructTypeConstr = true
	c := ts.c
	return c.MkImplies(ts.IsStruct(v),
		c.MkNot(c.MkApp(ts.nonStructTypeNameFunc, ts.GetMsgTypeName(ts.GetMessageRef(v)))))
}

// hasTruncatedFieldRule is whether v holds or embeds a selected field whose
// element rule was truncated.
func (ts *TypeSystem) hasTruncatedFieldRule(v *smt.Term) *smt.Term {
	return ts.c.MkApp(ts.hasTruncatedFieldRuleFunc, v)
}

// inInt32Range holds when v, if an int, fits in a signed 32-bit integer.
func (ts *TypeSystem) inInt32Range(v *smt.Term) *smt.Term {
	c := ts.c
	n := ts.GetInt(v)
	return c.MkImplies(ts.IsInt(v), c.MkAnd(c.MkGe(n, c.MkInt(math.MinInt32)), c.MkLe(n, c.MkInt(math.MaxInt32))))
}

// inUint32Range holds when v, if a uint, fits in an unsigned 32-bit integer.
func (ts *TypeSystem) inUint32Range(v *smt.Term) *smt.Term {
	c := ts.c
	n := ts.GetUint(v)
	return c.MkImplies(ts.IsUint(v), c.MkAnd(c.MkGe(n, c.MkInt(0)), c.MkLe(n, c.MkInt(maxUint32))))
}

// narrowToFloat returns d narrowed to single precision and widened back.
func (ts *TypeSystem) narrowToFloat(guard, d *smt.Term) *smt.Term {
	ts.undefinedFloats.merge(ts.c, d, guard)
	return ts.c.MkApp(ts.narrowFloatFunc, d)
}

// narrowToFloatIfDouble narrows v to single precision when it's a double.
func (ts *TypeSystem) narrowToFloatIfDouble(guard, v *smt.Term) *smt.Term {
	c := ts.c
	isDouble := ts.IsDouble(v)
	return c.MkITE(isDouble,
		ts.WrapDouble(ts.narrowToFloat(MkAndFlattened(c, guard, isDouble), ts.GetDouble(v))), v)
}

func (ts *TypeSystem) evalTrue(m smt.Model, t *smt.Term) (bool, error) {
	v, err := m.Eval(t, true)
	if err != nil {
		return false, err
	}
	return v.IsTrue(), nil
}

func (ts *TypeSystem) evalDouble(m smt.Model, t *smt.Term) (float64, error) {
	v, err := m.Eval(t, true)
	if err != nil {
		return 0, err
	}
	return ts.toFloat64(v)
}

func sameDoubleBits(a, b float64) bool {
	if math.IsNaN(a) || math.IsNaN(b) {
		return math.IsNaN(a) && math.IsNaN(b)
	}
	return math.Float64bits(a) == math.Float64bits(b)
}

func (ts *TypeSystem) defineFloatsContradictedBy(m smt.Model, defs []*smt.Term) ([]*smt.Term, error) {
	var escalate *smt.Term
	emittedPoint := false
	err := ts.undefinedFloats.each(func(d, guard *smt.Term) (bool, error) {
		active, err := ts.evalTrue(m, guard)
		if err != nil || !active {
			return false, err
		}
		value, err := ts.evalDouble(m, d)
		if err != nil {
			return false, err
		}
		actual, err := ts.evalDouble(m, ts.c.MkApp(ts.narrowFloatFunc, d))
		if err != nil {
			return false, err
		}
		if sameDoubleBits(float64(float32(value)), actual) {
			return false, nil
		}
		// A point lemma first, so concrete checks avoid bit-blasting.
		if !ts.pointRefinedFloats[d] {
			ts.pointRefinedFloats[d] = true
			defs = append(defs, ts.defineFloatAtValue(d, value))
			emittedPoint = true
		} else if escalate == nil {
			escalate = d
		}
		return false, nil
	})
	if err != nil {
		return nil, err
	}
	if !emittedPoint && escalate != nil {
		ts.narrowedFloats[escalate] = true
		defs = append(defs, ts.defineFloatNarrowing(escalate))
	}
	return defs, nil
}

func (ts *TypeSystem) defineFloatAtValue(d *smt.Term, value float64) *smt.Term {
	c := ts.c
	if math.IsNaN(value) {
		return c.MkImplies(c.MkFPIsNaN(d), c.MkEq(c.MkApp(ts.narrowFloatFunc, d), c.MkFPNaN(c.FPSortDouble())))
	}
	return c.MkEq(c.MkApp(ts.narrowFloatFunc, ts.MkFpDouble(value)), ts.MkFpDouble(float64(float32(value))))
}

func (ts *TypeSystem) defineFloatNarrowing(d *smt.Term) *smt.Term {
	c := ts.c
	rne := c.MkFPRoundNearestTiesToEven()
	narrowed := c.MkFPToFP(rne, c.MkFPToFP(rne, d, c.FPSortSingle()), c.FPSortDouble())
	return c.MkEq(c.MkApp(ts.narrowFloatFunc, d), narrowed)
}

func (ts *TypeSystem) registerMapValue(v, guard *smt.Term) {
	ts.uncanonicalizedMapValues.merge(ts.c, v, guard)
}

func (ts *TypeSystem) requireCanonicalMapValues() { ts.needsCanonicalMapValues = true }

func (ts *TypeSystem) recordMapLiteralSize(n int) {
	if n > ts.maxMapLiteralSize {
		ts.maxMapLiteralSize = n
	}
}

// defineMapValuesContradictedBy returns canonical absent-key constraints for
// the active maps in m whose absent entries aren't Unknown, matching map
// literals and the container validator.
func (ts *TypeSystem) defineMapValuesContradictedBy(m smt.Model, unrollLimit int) ([]*smt.Term, error) {
	if !ts.needsCanonicalMapValues {
		return nil, nil
	}
	c := ts.c
	limit := max(unrollLimit, ts.maxMapLiteralSize)
	var defs []*smt.Term
	err := ts.uncanonicalizedMapValues.each(func(v, guard *smt.Term) (bool, error) {
		active, err := ts.evalTrue(m, guard)
		if err != nil || !active {
			return false, err
		}
		isMap, err := ts.evalTrue(m, ts.IsMap(v))
		if err != nil || !isMap {
			return false, err
		}
		canonical := ts.canonicalMapValues(ts.GetMapRef(v), limit)
		ok, err := ts.evalTrue(m, canonical)
		if err != nil || ok {
			return false, err
		}
		defs = append(defs, c.MkImplies(ts.IsMap(v), canonical))
		return true, nil
	})
	return defs, err
}

func (ts *TypeSystem) canonicalMapValues(mapRef *smt.Term, limit int) *smt.Term {
	c := ts.c
	seq := ts.GetMapKeys(mapRef)
	n := c.MkLength(seq)
	values := ts.GetMapValues(mapRef)
	canon := c.MkConstArray(ts.celValueSort, ts.MkUnknown())
	for i := 0; i < limit; i++ {
		key := c.MkNth(seq, c.MkInt(int64(i)))
		canon = c.MkITE(c.MkLt(c.MkInt(int64(i)), n), c.MkStore(canon, key, c.MkSelect(values, key)), canon)
	}
	return c.MkImplies(c.MkLe(n, c.MkInt(int64(limit))), c.MkEq(values, canon))
}

// preferKnownTypeNamesOver returns assumptions that the valid values m makes
// types of unknown names (bogus in a witness) have known names instead. They
// only pick a better model: constraining every value eagerly is slow, and an
// unknown name may still be real.
func (ts *TypeSystem) preferKnownTypeNamesOver(m smt.Model) ([]*smt.Term, error) {
	c := ts.c
	var out []*smt.Term
	err := ts.unrestrictedTypeValues.each(func(v, guard *smt.Term) (bool, error) {
		active, err := ts.evalTrue(m, guard)
		if err != nil || !active {
			return false, err
		}
		value, err := m.Eval(v, true)
		if err != nil {
			return false, err
		}
		if !value.IsAppOf(ts.typeCons.Decl) || ts.typeNameSet[string(value.Args[0].Runes)] {
			return false, nil
		}
		name := ts.GetType(v)
		alts := make([]*smt.Term, len(ts.typeNames))
		for i, n := range ts.typeNames {
			alts[i] = c.MkEq(name, c.MkString(n))
		}
		out = append(out, c.MkOr(alts...))
		return true, nil
	})
	return out, err
}
