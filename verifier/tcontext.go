package verifier

import (
	"fmt"
	"strings"

	"cel.dev/cel-go/common/ast"
	"cel.dev/cel-go/common/types"

	"github.com/swist/cel-go-verifier/smt"
)

// translationContext is the state shared by the translators of one query.
type translationContext struct {
	c                *smt.Context
	ts               *TypeSystem
	tcg              *typeConstraintGenerator
	unrollLimit      int
	constraints      []*smt.Term
	constraintSet    map[*smt.Term]bool
	inputVars        []*smt.Term
	inputVarTypes    map[*smt.Term]*types.Type
	unmodeledResults []*smt.Term
	approxDescs      []string
	approxTerms      map[string][]*smt.Term
	symbolTable      map[string]tv
	localScope       map[string]tv
	typeProvider     TypeProvider

	anyTruncatedTypeConstraint         *smt.Term
	hasObservedTruncatedTypeConstraint bool
	hasTruncatedFieldRule              bool
	pendingFieldRulePropagations       []*smt.Term
}

func newTranslationContext(c *smt.Context, ts *TypeSystem, unrollLimit int, tp TypeProvider) *translationContext {
	return &translationContext{
		c: c, ts: ts, tcg: &typeConstraintGenerator{c: c, ts: ts, unrollLimit: unrollLimit},
		unrollLimit: unrollLimit, constraintSet: map[*smt.Term]bool{},
		inputVarTypes: map[*smt.Term]*types.Type{}, approxTerms: map[string][]*smt.Term{},
		symbolTable: map[string]tv{}, localScope: map[string]tv{}, typeProvider: tp,
		anyTruncatedTypeConstraint: c.MkBoolConst("!any_truncated_type_constraint"),
	}
}

// anyTruncatedTypeConstraintTerm is a constant that holds when any type
// constraint was truncated at the unroll limit.
func (x *translationContext) anyTruncatedTypeConstraintTerm() *smt.Term {
	x.hasObservedTruncatedTypeConstraint = true
	return x.anyTruncatedTypeConstraint
}

func (x *translationContext) recordTruncatedFieldRule(cond, container *smt.Term) {
	x.hasTruncatedFieldRule = true
	x.addConstraint(x.c.MkImplies(cond, x.ts.hasTruncatedFieldRule(container)))
}

func (x *translationContext) truncatedFieldRulePropagations() []*smt.Term {
	if !x.hasTruncatedFieldRule {
		return nil
	}
	return append([]*smt.Term(nil), x.pendingFieldRulePropagations...)
}

// propagateTruncatedTypeConstraint marks container as having a truncated type
// constraint or field rule if any of elements does, unless it's an error or
// unknown: those are shared terms that hold no elements.
func (x *translationContext) propagateTruncatedTypeConstraint(container *smt.Term, elements []*smt.Term) {
	c, ts := x.c, x.ts
	isErrOrUnk := ts.IsErrorOrUnknown(container)
	hasTruncated := c.MkOr(isErrOrUnk, ts.hasTruncatedTypeConstraint(container))
	hasTruncatedRule := c.MkOr(isErrOrUnk, ts.hasTruncatedFieldRule(container))
	for _, e := range elements {
		x.addConstraint(c.MkImplies(ts.hasTruncatedTypeConstraint(e), hasTruncated))
		x.pendingFieldRulePropagations = append(x.pendingFieldRulePropagations,
			c.MkImplies(ts.hasTruncatedFieldRule(e), hasTruncatedRule))
	}
}

// mkOptionalOf returns an optional holding value.
func (x *translationContext) mkOptionalOf(value *smt.Term) *smt.Term {
	ts := x.ts
	ref := x.c.MkApp(ts.OptionalOfRefFunc(), value)
	x.addConstraint(x.c.MkEq(ts.GetOptionalValue(ref), value))
	x.addConstraint(ts.OptHasValue(ref))
	return ts.MkOptionalOf(ref)
}

func (x *translationContext) addConstraint(t *smt.Term) {
	if !x.constraintSet[t] {
		x.constraintSet[t] = true
		x.constraints = append(x.constraints, t)
	}
}

// constrainValidValue constrains value to be a CEL value whenever guard holds.
func (x *translationContext) constrainValidValue(guard, value *smt.Term) {
	x.addConstraint(x.c.MkImplies(guard, x.ts.IsValidValue(value, guard)))
}

func (x *translationContext) addInputVariable(v *smt.Term, t *types.Type) {
	if _, ok := x.inputVarTypes[v]; !ok {
		x.inputVars = append(x.inputVars, v)
	}
	x.inputVarTypes[v] = t
}

// guaranteedType is the declared type of an input variable, or dyn.
func (x *translationContext) guaranteedType(v *smt.Term) *types.Type {
	if t, ok := x.inputVarTypes[v]; ok {
		return t
	}
	return types.DynType
}

// guaranteedTypeOf is a constant's type, an input variable's declared type, or dyn.
func (x *translationContext) guaranteedTypeOf(v tv, a *ast.AST) *types.Type {
	if v.isLiteral(ast.LiteralKind) {
		return v.staticType(a)
	}
	return x.guaranteedType(v.z3)
}

// isTruncatedMap holds for maps with more keys than the unroll limit.
func (x *translationContext) isTruncatedMap(v *smt.Term) *smt.Term {
	c, ts := x.c, x.ts
	return x.recordUnrollLimitApproximation(c.MkAnd(
		ts.IsMap(v),
		c.MkGt(c.MkLength(ts.GetMapKeys(ts.GetMapRef(v))), c.MkInt(int64(x.unrollLimit)))))
}

// recordApproximation records description as a reason results are
// approximate where cond holds, and returns the term to use for cond.
func (x *translationContext) recordApproximation(description string, cond *smt.Term) *smt.Term {
	if cond.IsFalse() {
		return cond
	}
	// Bind every condition to a fresh constant so terms never alias
	// subexpressions or get flipped under negation when checking individual
	// approximation sources.
	term := x.c.MkFreshConst("!approx", x.c.BoolSort())
	x.addConstraint(x.c.MkEq(term, cond))
	if _, ok := x.approxTerms[description]; !ok {
		x.approxDescs = append(x.approxDescs, description)
	}
	x.approxTerms[description] = append(x.approxTerms[description], term)
	return term
}

func (x *translationContext) recordUnrollLimitApproximation(cond *smt.Term) *smt.Term {
	return x.recordApproximation(fmt.Sprintf("lists and maps longer than the unroll limit (%d)", x.unrollLimit), cond)
}

func (x *translationContext) recordCallApproximation(fn string, cond *smt.Term) *smt.Term {
	return x.recordApproximation("calls to `"+fn+"`", cond)
}

// approximationSources returns the descriptions of the approximations that
// alone make taint hold in m.
func (x *translationContext) approximationSources(m smt.Model, taint *smt.Term) ([]string, error) {
	var out []string
	for _, d := range x.approxDescs {
		var others []*smt.Term
		for _, o := range x.approxDescs {
			if o != d {
				others = append(others, x.approxTerms[o]...)
			}
		}
		v, err := m.Eval(x.withoutApproximation(taint, others), true)
		if err != nil {
			return nil, err
		}
		if v.IsTrue() {
			out = append(out, d)
		}
	}
	return out, nil
}

func (x *translationContext) withoutApproximation(e *smt.Term, terms []*smt.Term) *smt.Term {
	falses := make([]*smt.Term, len(terms))
	for i := range falses {
		falses[i] = x.c.MkFalse()
	}
	return x.c.Substitute(e, terms, falses)
}

func (x *translationContext) addUnmodeledResult(cond *smt.Term) {
	x.unmodeledResults = append(x.unmodeledResults, cond)
}

func (x *translationContext) hasUnmodeledResult() *smt.Term {
	return MkOrFlattened(x.c, x.unmodeledResults...)
}

func (x *translationContext) bindSymbol(name string, v tv) { x.symbolTable[name] = v }

func (x *translationContext) lookupSymbol(name string) (tv, bool) {
	if v, ok := x.localScope[name]; ok {
		return v, true
	}
	v, ok := x.symbolTable[strings.TrimPrefix(name, ".")]
	return v, ok
}

func (x *translationContext) computeSymbolIfAbsent(raw string, f func(string) tv) tv {
	if v, ok := x.localScope[raw]; ok {
		return v
	}
	name := strings.TrimPrefix(raw, ".")
	if v, ok := x.symbolTable[name]; ok {
		return v
	}
	v := f(name)
	x.symbolTable[name] = v
	return v
}

// withScope binds name to v while running f, then restores the previous binding.
func withScope[T any](x *translationContext, name string, v tv, f func() T) T {
	prev, had := x.localScope[name]
	x.localScope[name] = v
	defer func() {
		if had {
			x.localScope[name] = prev
		} else {
			delete(x.localScope, name)
		}
	}()
	return f()
}
