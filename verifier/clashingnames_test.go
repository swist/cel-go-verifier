package verifier_test

import (
	"testing"

	"cel.dev/cel-go/cel"

	"github.com/swist/cel-go-verifier/verifier"
)

// Variables can have the names that the encoding uses for itself, or that Z3 does.
func TestClashingVariableNames(t *testing.T) {
	requireZ3(t)
	for _, name := range []string{
		"x", "Bool", "Int", "Uint", "Double", "String", "Bytes", "CelType", "Timestamp", "Duration", "CelError",
		"CelUnknown", "Optional", "List", "Map", "Message", "CelNull", "getInt", "getListRef", "as_seq", "map_keys",
		"opt_value", "add_list", "string_to_int", "NaN", "RNE", "roundNearestTiesToEven", "roundTowardZero",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			for _, c := range []struct {
				typ  *cel.Type
				expr string
				want verifier.Status
				all  string // the whole counterexample
			}{
				{cel.IntType, name + " == 7 || " + name + " != 7", verifier.Verified, ""},
				{cel.IntType, name + " != 7", verifier.Violated, " Counterexample input:\n  " + name + " = 7"},
				{cel.StringType, name + " != 'a'", verifier.Violated, " Counterexample input:\n  " + name + " = \"a\""},
				{cel.DoubleType, name + " + 1.0 != 3.0 || " + name + " < 2.5", verifier.Verified, ""},
				{cel.StringType, name + " != '7' || int(" + name + ") == 7", verifier.Inconclusive, " Potential counterexample input:\n  " + name + " = \"7\""},
				{cel.ListType(cel.IntType), "size(" + name + " + [1]) == size(" + name + ") + 1", verifier.Verified, ""},
			} {
				env, err := cel.NewEnv(cel.Variable(name, c.typ))
				if err != nil {
					t.Fatal(err)
				}
				a, iss := env.Compile(c.expr)
				if iss.Err() != nil {
					t.Fatal(iss.Err())
				}
				v, err := verifier.New(env, verifier.Backend(testBackend()))
				if err != nil {
					t.Fatal(err)
				}
				if r, err := v.IsAlwaysTrue(a); err != nil || r.Status != c.want || r.Counterexample != c.all {
					t.Errorf("%s: %v %q, %v", c.expr, r.Status, r.Message(), err)
				}
			}
		})
	}
}
