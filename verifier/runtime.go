package verifier

import (
	"errors"
	"fmt"
	"math"
	"strings"

	"cel.dev/cel-go/cel"
	"cel.dev/cel-go/common/ast"
	"cel.dev/cel-go/common/types"
	"cel.dev/cel-go/common/types/ref"
	"cel.dev/cel-go/common/types/traits"
)

// runtimeCheck is whether the runtime agrees a witness is a match, if it
// checked it, and a note for the message.
type runtimeCheck struct {
	checked, match bool
	note           string
}

type runtimeChecker func(w *Witness, countInternalErrors bool) runtimeCheck

func uncheckedRuntime(*Witness, bool) runtimeCheck { return runtimeCheck{} }

func runtimeCheckFailed(reason string) runtimeCheck {
	if !strings.HasSuffix(reason, ".") {
		reason += "."
	}
	return runtimeCheck{note: " The CEL runtime couldn't check it: " + reason}
}

// evaluationError stands for every evaluation error, matching the verifier's single error value.
var evaluationError = types.NewErr("evaluation error")

// runtimeCheck checks a witness's inputs with the runtime, if refinement is
// on and they're exact. Unknowns aren't inputs the runtime can take.
func (v *Verifier) runtimeCheck(bound []BoundSymbol, isMatch func([]ref.Val) bool, asts ...*cel.Ast) runtimeChecker {
	if !v.cegar || len(v.unknownIdents) > 0 {
		return uncheckedRuntime
	}
	return func(w *Witness, _ bool) runtimeCheck {
		inputs, ok := exactInputs(w)
		if !ok {
			return runtimeCheck{}
		}
		results, err := v.evaluate(inputs, bound, asts)
		if err != nil {
			return runtimeCheckFailed(err.Error())
		}
		return runtimeCheck{checked: true, match: isMatch(results)}
	}
}

// exactInputs returns the witness's inputs, if every value is exact.
func exactInputs(w *Witness) (map[string]any, bool) {
	if w == nil {
		return nil, false
	}
	out := map[string]any{}
	for n, val := range w.Variables {
		if val.Value == nil {
			return nil, false
		}
		out[n] = val.Value
	}
	return out, true
}

// evaluate returns the values of asts for inputs and bound symbols, with
// errors as one value. It fails if the runtime can't evaluate one, e.g. a
// function has no binding, or it evaluates to unknowns.
func (v *Verifier) evaluate(inputs map[string]any, bound []BoundSymbol, asts []*cel.Ast) ([]ref.Val, error) {
	var uncheckable error
	vars := map[string]any{}
	for k, val := range inputs {
		vars[k] = val
	}
	// Like the verifier, a symbol reads only the symbols before it.
	for _, b := range bound {
		visible := map[string]any{}
		for k, val := range vars {
			visible[k] = val
		}
		b := b
		var memo ref.Val
		vars[b.Name] = func() ref.Val {
			if memo == nil {
				val, err := v.eval(b.AST, visible)
				if err != nil {
					if uncheckable == nil {
						uncheckable = fmt.Errorf("reading `%s`: %w", b.Name, err)
					}
					memo = evaluationError
				} else {
					memo = val
				}
			}
			return memo
		}
	}
	var results []ref.Val
	for _, a := range asts {
		val, err := v.eval(a, vars)
		if err != nil {
			return nil, err
		}
		if uncheckable != nil && types.IsError(val) {
			return nil, uncheckable
		}
		results = append(results, val)
	}
	return results, nil
}

func (v *Verifier) eval(a *cel.Ast, vars map[string]any) (ref.Val, error) {
	prg, err := v.env.Program(a)
	if err != nil {
		return nil, err
	}
	val, _, err := prg.Eval(vars)
	if err != nil {
		if fn, ok := v.unboundFunction(a.NativeRep()); ok {
			return nil, fmt.Errorf("No matching overload for function '%s'", fn)
		}
		return evaluationError, nil
	}
	if types.IsUnknown(val) {
		return nil, errors.New("it evaluated to unknowns")
	}
	if types.IsError(val) {
		return evaluationError, nil
	}
	return val, nil
}

// unboundFunction returns a function a calls that has no runtime binding.
func (v *Verifier) unboundFunction(a *ast.AST) (string, bool) {
	fns := v.env.Functions()
	for id, r := range a.ReferenceMap() {
		if len(r.OverloadIDs) == 0 {
			continue
		}
		e := findExpr(a.Expr(), id)
		if e == nil || e.Kind() != ast.CallKind {
			continue
		}
		name := e.AsCall().FunctionName()
		d, ok := fns[name]
		if !ok || d.HasSingletonBinding() || d.HasLateBinding() || specialForms[name] {
			continue
		}
		bound := false
		for _, o := range d.OverloadDecls() {
			for _, rid := range r.OverloadIDs {
				if o.ID() == rid && o.HasBinding() {
					bound = true
				}
			}
		}
		if !bound {
			return name, true
		}
	}
	return "", false
}

var specialForms = map[string]bool{
	"_&&_": true, "_||_": true, "_?_:_": true, "@not_strictly_false": true, "cel.@block": true,
	"_[?_]": true, "_?._": true, "or": true, "orValue": true,
}

func findExpr(e ast.Expr, id int64) ast.Expr {
	var found ast.Expr
	ast.PreOrderVisit(e, ast.NewExprVisitor(func(x ast.Expr) {
		if x.ID() == id {
			found = x
		}
	}))
	return found
}

// runtimeEqual compares runtime results the way Java's Object.equals does:
// values of different types differ, and doubles compare by bits.
func runtimeEqual(a, b ref.Val) bool {
	if a == evaluationError || b == evaluationError {
		return a == b
	}
	if a.Type() != b.Type() {
		return false
	}
	switch x := a.(type) {
	case types.Double:
		y := b.(types.Double)
		if math.IsNaN(float64(x)) || math.IsNaN(float64(y)) {
			return math.IsNaN(float64(x)) && math.IsNaN(float64(y))
		}
		return math.Float64bits(float64(x)) == math.Float64bits(float64(y))
	case traits.Lister:
		y := b.(traits.Lister)
		if x.Size() != y.Size() {
			return false
		}
		n := int64(x.Size().(types.Int))
		for i := int64(0); i < n; i++ {
			if !runtimeEqual(x.Get(types.Int(i)), y.Get(types.Int(i))) {
				return false
			}
		}
		return true
	case traits.Mapper:
		y := b.(traits.Mapper)
		if x.Size() != y.Size() {
			return false
		}
		for it := x.Iterator(); it.HasNext() == types.True; {
			k := it.Next()
			yv, ok := y.Find(k)
			if !ok || !runtimeEqual(x.Get(k), yv) {
				return false
			}
		}
		return true
	}
	return a.Equal(b) == types.True
}

func runtimeTrue(v ref.Val) bool { return v == types.True }
