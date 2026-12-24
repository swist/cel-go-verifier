package verifier_test

import (
	"fmt"
	"os"
	"sort"
	"strings"
	"sync"
	"testing"
)

// Reasons the Go port's verdict legitimately differs from cel-java's.
const (
	// The verifier models cel-java's semantics; the cel-go runtime oracle
	// refutes the witness, so the verdict is a sound INCONCLUSIVE.
	celGoRuntime = "cel-go's runtime "
	// The upstream test fails against cel-java at dev.cel 0.15.0 as well
	// (javaref pins the newest published runtime, which predates the test).
	javaFailsToo = "fails in cel-java at dev.cel 0.15.0 too"
	celGoChecker = "cel-go's checker "
	modelChoice  = "Z3 picked another model, so the witness differs"
)

// behaviorDivergences are the Go tests whose verdict or message differs from
// cel-java's for a reason outside the verifier. Each entry must still diverge:
// TestMain fails when one no longer does.
var behaviorDivergences = map[string]string{
	"TestIsAlwaysTrueInconclusive/OR_WITH_DYN_ALTERNATIVE":                    javaFailsToo,
	"TestIsAlwaysTrueViolation/FIELD_OF_MESSAGE_OR_NULL":                      javaFailsToo,
	"TestIsAlwaysTrueViolation/NARROWED_LIST_INDEX_DOES_NOT_CONSTRAIN_INPUTS": javaFailsToo,
	"TestIsAlwaysTrueViolation/NULLABLE_CONDITIONAL":                          javaFailsToo,
	"TestIsSatisfiableSuccess/DYN_TYPE_PARAMETER_JOIN":                        javaFailsToo,
	"TestIsSatisfiableSuccess/OR_VALUE_OF_DYN_NAN":                            javaFailsToo,

	"TestVerifyEquivalenceViolation/DURATION_STRUCT_NANOS_TOO_LARGE_FAILS":                         javaFailsToo + "; " + celGoRuntime + "doesn't range-check Duration literals",
	"TestVerifyEquivalenceViolation/DURATION_STRUCT_NANOS_TOO_SMALL_FAILS":                         javaFailsToo + "; " + celGoRuntime + "doesn't range-check Duration literals",
	"TestVerifyEquivalenceViolation/DURATION_STRUCT_SECONDS_OVERFLOW_FAILS":                        javaFailsToo + "; " + celGoRuntime + "doesn't range-check Duration literals",
	"TestVerifyEquivalenceViolation/DURATION_STRUCT_SECONDS_UNDERFLOW_FAILS":                       javaFailsToo + "; " + celGoRuntime + "doesn't range-check Duration literals",
	"TestVerifyEquivalenceViolation/DURATION_STRUCT_SIGN_MISMATCH_NEG_POS_FAILS":                   javaFailsToo + "; " + celGoRuntime + "doesn't range-check Duration literals",
	"TestVerifyEquivalenceViolation/DURATION_STRUCT_SIGN_MISMATCH_POS_NEG_FAILS":                   javaFailsToo + "; " + celGoRuntime + "doesn't range-check Duration literals",
	"TestVerifyEquivalenceViolation/TIMESTAMP_STRUCT_ABOVE_MAX_FAILS":                              javaFailsToo + "; " + celGoRuntime + "doesn't range-check Timestamp literals",
	"TestVerifyEquivalenceViolation/TIMESTAMP_STRUCT_BELOW_MIN_FAILS":                              javaFailsToo + "; " + celGoRuntime + "doesn't range-check Timestamp literals",
	"TestVerifyEquivalenceViolation/TIMESTAMP_STRUCT_NANOS_NEGATIVE_FAILS":                         javaFailsToo + "; " + celGoRuntime + "doesn't range-check Timestamp literals",
	"TestVerifyEquivalenceViolation/TIMESTAMP_STRUCT_NANOS_TOO_LARGE_FAILS":                        javaFailsToo + "; " + celGoRuntime + "doesn't range-check Timestamp literals",
	"TestVerifyEquivalenceViolation/TIMESTAMP_STRUCT_TO_INT_NEGATIVE_SECONDS_NEGATIVE_NANOS_FAILS": javaFailsToo + "; " + celGoRuntime + "doesn't range-check Timestamp literals",

	"TestIsAlwaysTrueViolation/MAP_LITERAL_REPEATED_KEY":                            celGoRuntime + "accepts map literals with repeated keys",
	"TestIsAlwaysTrueViolation/MAP_LITERAL_NUMERICALLY_REPEATED_KEY":                celGoRuntime + "accepts map literals with numerically equal keys",
	"TestIsAlwaysTrueViolation/MAP_LITERAL_VARIABLE_KEY_REPEATED":                   celGoRuntime + "accepts map literals with repeated keys",
	"TestIsAlwaysTrueViolation/MAP_LITERAL_PRESENT_OPTIONAL_KEY_REPEATED":           celGoRuntime + "accepts map literals with repeated keys",
	"TestIsAlwaysTrueViolation/MAP_LITERAL_RANGE_REPEATED_KEY":                      celGoRuntime + "accepts map literals with repeated keys",
	"TestIsAlwaysTrueViolation/REPEATED_ANY_OPTIONAL_REJECTED":                      celGoRuntime + "packs optionals into google.protobuf.Any",
	"TestIsAlwaysTrueViolation/ANY_FIELD_OPTIONAL_REJECTED":                         celGoRuntime + "packs optionals into google.protobuf.Any",
	"TestIsAlwaysTrueViolation/STRUCT_LITERAL_ANY_OPTIONAL_REJECTED":                celGoRuntime + "packs optionals into google.protobuf.Any",
	"TestIsAlwaysTrueViolation/JSON_VALUE_NON_JSON_MESSAGE":                         celGoRuntime + "converts any message to google.protobuf.Value",
	"TestIsAlwaysTrueViolation/NARROWED_OPTIONAL_MAP_SELECTED":                      celGoRuntime + "reads a field of optional(int) as optional.none(), not an error",
	"TestUnconditionalErrorFailsVerification/HAS_FIELD_OF_DYN_SCALAR":               celGoRuntime + "evaluates has() on a scalar to false, not an error",
	"TestUnconditionalErrorFailsVerification/HAS_FIELD_OF_DYN_SCALAR#01":            celGoRuntime + "evaluates has() on a scalar to false, not an error",
	"TestUnconditionalErrorFailsVerification/OPTIONAL_CHAINING_SELECT_FROM_NULL":    celGoRuntime + "reads a field of null through ?. as optional.none(), not an error",
	"TestUnconditionalErrorFailsVerification/OPTIONAL_CHAINING_SELECT_FROM_NULL#01": celGoRuntime + "reads a field of null through ?. as optional.none(), not an error",

	"TestIsSatisfiableFailure/TYPE_EQUALS_STRUCT":        celGoChecker + "types google.protobuf.Struct as type(map(string, dyn)), and its runtime can't evaluate it",
	"TestIsSatisfiableFailure/TYPE_EQUALS_NULL_VALUE":    celGoChecker + "doesn't declare enum types as identifiers",
	"TestIsSatisfiableFailure/DYN_BUILT_IN_MESSAGE_NAME": celGoChecker + "doesn't declare enum types as identifiers",

	"TestVerifyEquivalenceCounterexampleFormat/MAP_UNCONSTRAINED": intermittent + modelChoice,

	"TestIsAlwaysTrueViolation/JSON_VALUE_DYNAMIC_OPTIONAL_ABSENT_MOVES_TO_TAIL": intermittent + celGoRuntime + "sets a literal's oneof members in map order, so either one may win",
}

// intermittent marks divergences that only sometimes occur; they're exempt from
// the check that every entry still diverges.
const intermittent = "intermittent: "

var divergenceState struct {
	sync.Mutex
	ran, seen map[string]bool
}

func noteRan(t testing.TB) {
	divergenceState.Lock()
	defer divergenceState.Unlock()
	if divergenceState.ran == nil {
		divergenceState.ran = map[string]bool{}
	}
	divergenceState.ran[t.Name()] = true
}

// diverges reports whether t is a known divergence, logging the reason for a
// failed expectation. Callers report the failure only when it isn't.
func diverges(t testing.TB, failure string) bool {
	t.Helper()
	reason, ok := behaviorDivergences[t.Name()]
	if !ok {
		return false
	}
	divergenceState.Lock()
	if divergenceState.seen == nil {
		divergenceState.seen = map[string]bool{}
	}
	divergenceState.seen[t.Name()] = true
	divergenceState.Unlock()
	t.Logf("differs from cel-java as expected (%s): %s", reason, failure)
	return true
}

// staleDivergences lists the known divergences that ran and no longer diverge.
func staleDivergences() []string {
	divergenceState.Lock()
	defer divergenceState.Unlock()
	var stale []string
	for name := range behaviorDivergences {
		if divergenceState.ran[name] && !divergenceState.seen[name] && !strings.HasPrefix(behaviorDivergences[name], intermittent) {
			stale = append(stale, name)
		}
	}
	sort.Strings(stale)
	return stale
}

func reportStaleDivergences() int {
	stale := staleDivergences()
	for _, name := range stale {
		fmt.Fprintf(os.Stderr, "%s no longer differs from cel-java: remove it from behaviorDivergences\n", name)
	}
	if len(stale) > 0 {
		return 1
	}
	return 0
}
