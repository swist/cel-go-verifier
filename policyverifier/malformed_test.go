package policyverifier_test

import (
	"strings"
	"testing"

	"github.com/swist/cel-go-verifier/policyverifier"
	"github.com/swist/cel-go-verifier/verifier"
)

// A misspelt or missing key must not make an invariant hold for every input.
func TestMalformedVerificationIsRejected(t *testing.T) {
	const rule = "name: p\nrule:\n  match:\n    - output: \"'ALLOW'\"\nverification:\n"
	for name, c := range map[string]struct{ section, want string }{
		"assert misspelt":     {"  invariants:\n    - id: a\n      asert: \"false\"\n", "unexpected key in invariant block: asert"},
		"assume misspelt":     {"  invariants:\n    - id: a\n      assumes: x > 0\n      assert: \"true\"\n", "unexpected key in invariant block: assumes"},
		"no assert":           {"  invariants:\n    - id: a\n", "invariant 'a' needs an assert"},
		"empty assert":        {"  invariants:\n    - id: a\n      assert: []\n", "invariant 'a' needs an assert"},
		"no id":               {"  invariants:\n    - assert: \"false\"\n", "an invariant needs an id"},
		"invariants misspelt": {"  invariant:\n    - id: a\n      assert: \"false\"\n", "unexpected key in verification block: invariant"},
	} {
		t.Run(name, func(t *testing.T) {
			if _, err := policyverifier.Parse(rule+c.section, "p.yaml"); err == nil || !strings.Contains(err.Error(), c.want) {
				t.Errorf("got error %v, want %q", err, c.want)
			}
		})
	}
	if _, err := policyverifier.Parse(rule+"  variables:\n    - v: x > 0\n  invariants:\n    - id: a\n      description: d\n      assume: variables.v\n      assert: [\"true\"]\n", "p.yaml"); err != nil {
		t.Error(err)
	}
}

func TestInvariantWithoutAssertIsRejected(t *testing.T) {
	env := baseEnv(t)
	v, err := verifier.New(env)
	if err != nil {
		t.Fatal(err)
	}
	p, err := policyverifier.Parse("name: p\nrule:\n  match:\n    - output: \"'ALLOW'\"\n", "p.yaml")
	if err != nil {
		t.Fatal(err)
	}
	_, err = policyverifier.New(env, v).VerifyInvariantsOf(p, &policyverifier.Verification{Invariants: []policyverifier.Invariant{{ID: "a"}}})
	if err == nil || !strings.Contains(err.Error(), "has no assert") {
		t.Errorf("got error %v", err)
	}
}
