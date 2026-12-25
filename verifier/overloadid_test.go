package verifier

import (
	"testing"

	"cel.dev/cel-go/cel"

	"github.com/swist/cel-go-verifier/smt/z3proc"
)

// g has the overloads "a" and "b", and f has one that is called "a|b".
func TestOverloadIDWithBar(t *testing.T) {
	b := z3proc.New()
	if !b.Available() {
		t.Skip("no z3")
	}
	env, err := cel.NewEnv(
		cel.Variable("x", cel.DynType),
		cel.Function("g",
			cel.Overload("a", []*cel.Type{cel.IntType}, cel.IntType),
			cel.Overload("b", []*cel.Type{cel.StringType}, cel.IntType)),
		cel.Function("f", cel.Overload("a|b", []*cel.Type{cel.DynType}, cel.IntType)))
	if err != nil {
		t.Fatal(err)
	}
	v, err := New(env, Backend(b))
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range []string{"g(x) == f(x)", "f(x) == g(x)"} {
		a, iss := env.Compile(s)
		if iss.Err() != nil {
			t.Fatal(iss.Err())
		}
		if r, err := v.IsAlwaysTrue(a); err != nil || r.Status == Verified {
			t.Errorf("%s, which are different functions: %v, %v", s, r.Status, err)
		}
	}
}
