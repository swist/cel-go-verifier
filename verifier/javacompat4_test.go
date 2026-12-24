package verifier_test

import (
	"cel.dev/cel-go/cel"
	"encoding/json"
	"os"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/swist/cel-go-verifier/verifier"
)

// Mirrors of the CelVerifierZ3ImplTest methods added upstream after the
// first port, whose parameters testdata/golden/params.json lists (from
// javaref/scripts/params.py).

type paramCase struct {
	Name   string            `json:"name"`
	Golden string            `json:"golden"`
	Args   map[string]string `json:"args"`
}

var (
	paramsOnce sync.Once
	params     map[string][]paramCase
)

// paramTable runs fn for each parameter of a cel-java test method, as
// subtests named like its goldens.
func paramTable(t *testing.T, method string, fn func(t *testing.T, g *goldenRun, args map[string]string)) {
	paramsOnce.Do(func() {
		b, err := os.ReadFile("../testdata/golden/params.json")
		if err != nil {
			panic(err)
		}
		if err := json.Unmarshal(b, &params); err != nil {
			panic(err)
		}
	})
	cases, ok := params[method]
	if !ok {
		t.Fatalf("no parameters for %s", method)
	}
	for _, c := range cases {
		c := c
		if c.Golden == "" {
			t.Fatalf("%s: no golden for %q", method, c.Name)
		}
		golden := strings.TrimPrefix(c.Golden, z3)
		sub := strings.TrimSuffix(strings.TrimPrefix(golden, method+"["), "]")
		t.Run(sub, func(t *testing.T) {
			t.Parallel()
			if reason, ok := procBehaviorDivergences[t.Name()]; ok && !cgoBackend {
				diverges(t, "not run: "+reason)
				t.SkipNow()
			}
			g := newGoldenRun(t, z3+golden)
			fn(t, g, c.Args)
			g.check()
		})
	}
}

// expr is a test's String parameter.
func expr(args map[string]string) string {
	if e, ok := args["expr"]; ok {
		return e
	}
	return args["value"]
}

func parseStatus(t *testing.T, s string) verifier.Status {
	switch s {
	case "VERIFIED":
		return verifier.Verified
	case "VIOLATED":
		return verifier.Violated
	case "INCONCLUSIVE":
		return verifier.Inconclusive
	}
	t.Fatalf("unknown status %q", s)
	return 0
}

// assertExact is CelVerifierZ3ImplTest.assertExact: an exact verdict, not
// one the runtime confirmed.
func assertExact(t *testing.T, r verifier.Result, want verifier.Status) {
	t.Helper()
	expectStatus(t, r, want)
	if strings.Contains(r.Message(), "CEL runtime") {
		if msg := "message mentions the CEL runtime: " + r.Message(); !diverges(t, msg) {
			t.Error(msg)
		}
	}
}

// assertRuntimeConfirmed is CelVerifierZ3ImplTest.assertRuntimeConfirmed.
func assertRuntimeConfirmed(t *testing.T, r verifier.Result, want verifier.Status) {
	t.Helper()
	expectStatus(t, r, want)
	expectContains(t, r.Message(), "CEL runtime confirmed")
}

// assertInconclusive is CelVerifierZ3ImplTest.assertInconclusive.
func assertInconclusive(t *testing.T, r verifier.Result, candidate, sources string) {
	t.Helper()
	expectStatus(t, r, verifier.Inconclusive)
	want := "Inconclusive: " + candidate + " may exist, but it depends on what the verifier doesn't model exactly: " + sources + "."
	if r.Reason != want {
		if msg := "reason " + r.Reason + ", want " + want; !diverges(t, msg) {
			t.Error(msg)
		}
	}
}

func expectContains(t *testing.T, s, sub string) {
	t.Helper()
	if !strings.Contains(s, sub) {
		if msg := "message " + s + " doesn't contain " + sub; !diverges(t, msg) {
			t.Error(msg)
		}
	}
}

func expectNotContains(t *testing.T, s, sub string) {
	t.Helper()
	if strings.Contains(s, sub) {
		if msg := "message " + s + " contains " + sub; !diverges(t, msg) {
			t.Error(msg)
		}
	}
}

// Verifier configurations of CelVerifierZ3ImplTest over CEL.
var (
	checked   = verifier.EnableCEGAR(true)  // VERIFIER, checkedVerifier(CEL)
	unchecked = verifier.EnableCEGAR(false) // UNCHECKED_VERIFIER, newVerifier(CEL)
)

const coverageTimeout = 3 * time.Minute

func TestIsAlwaysTrueNumericWidthFloatAndOpenEnumIsExact(t *testing.T) {
	paramTable(t, "isAlwaysTrue_numericWidthFloatAndOpenEnum_isExact", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), a["expr"])
		assertExact(t, must(t)(g.verifier(checked).IsAlwaysTrue(ast)), parseStatus(t, a["expected"]))
	})
}

func TestIsAlwaysTrueSelectedContainerRoundTripsIsExact(t *testing.T) {
	paramTable(t, "isAlwaysTrue_selectedContainerRoundTrips_isExact", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), a["expr"])
		v := g.verifier(checked, verifier.Timeout(coverageTimeout))
		assertExact(t, must(t)(v.IsAlwaysTrue(ast)), parseStatus(t, a["expected"]))
	})
}

func TestIsAlwaysTrueInvalidContainerEntryReturnsExactViolated(t *testing.T) {
	paramTable(t, "isAlwaysTrue_invalidContainerEntry_returnsExactViolated", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		v := g.verifier(unchecked, verifier.ComprehensionUnrollLimit(1))
		assertExact(t, must(t)(v.IsAlwaysTrue(ast)), verifier.Violated)
	})
}

func TestIsAlwaysTrueContainerPastZeroUnrollLimitReturnsInconclusive(t *testing.T) {
	paramTable(t, "isAlwaysTrue_containerPastZeroUnrollLimit_returnsInconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		v := g.verifier(unchecked, verifier.ComprehensionUnrollLimit(0))
		assertInconclusive(t, must(t)(v.IsAlwaysTrue(ast)), "a counterexample", "lists and maps longer than the unroll limit (0)")
	})
}

func TestIsAlwaysTrueJSONConversionInProtoFieldsRuntimeConfirmedViolated(t *testing.T) {
	paramTable(t, "isAlwaysTrue_jsonConversionInProtoFields_runtimeConfirmedViolated", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		r := must(t)(g.verifier(checked).IsAlwaysTrue(ast))
		expectStatus(t, r, verifier.Violated)
		expectContains(t, r.Message(), "The CEL runtime confirmed a counterexample the verifier approximated.")
	})
}

func TestIsAlwaysTrueAnyLiteralReturnsInconclusive(t *testing.T) {
	paramTable(t, "isAlwaysTrue_anyLiteral_returnsInconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		r := must(t)(g.verifier(checked).IsAlwaysTrue(ast))
		expectStatus(t, r, verifier.Inconclusive)
		expectContains(t, r.Reason, "unpacking google.protobuf.Any literals")
	})
}

func TestIsAlwaysTrueAnyLiteralMismatchedValueReturnsViolated(t *testing.T) {
	single(t, "isAlwaysTrue_anyLiteralMismatchedValue_returnsViolated", func(t *testing.T, g *goldenRun) {
		ast := compile(t, javaTestEnv(t), `google.protobuf.Any{type_url: 'type.googleapis.com/google.protobuf.Int64Value', value: b'\x08\x2a'} == 0`)
		assertRuntimeConfirmed(t, must(t)(g.verifier(checked).IsAlwaysTrue(ast)), verifier.Violated)
	})
}

func TestIsAlwaysTrueInSelectedRepeatedFieldPastUnrollLimitReturnsInconclusive(t *testing.T) {
	paramTable(t, "isAlwaysTrue_inSelectedRepeatedFieldPastUnrollLimit_returnsInconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		v := g.verifier(checked, verifier.Timeout(coverageTimeout))
		assertInconclusive(t, must(t)(v.IsAlwaysTrue(ast)), "a counterexample", "lists and maps longer than the unroll limit (5)")
	})
}

func TestIsAlwaysTrueInSelectedRepeatedFieldWithinUnrollLimitReturnsVerified(t *testing.T) {
	paramTable(t, "isAlwaysTrue_inSelectedRepeatedFieldWithinUnrollLimit_returnsVerified", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		assertExact(t, must(t)(g.verifier(checked).IsAlwaysTrue(ast)), verifier.Verified)
	})
}

func TestIsAlwaysTrueLargeLiteralEndingInNullVerifiedWithinTimeout(t *testing.T) {
	single(t, "isAlwaysTrue_largeLiteralEndingInNull_verifiedWithinTimeout", func(t *testing.T, g *goldenRun) {
		ones := strings.TrimSuffix(strings.Repeat("1, ", 63), ", ")
		as := strings.TrimSuffix(strings.Repeat("'a', ", 63), ", ")
		v := g.verifier(checked, verifier.Timeout(5*time.Second))
		env := javaTestEnv(t)
		assertExact(t, must(t)(v.IsAlwaysTrue(compile(t, env,
			"size(TestAllTypes{repeated_int64_wrapper: ["+ones+", null]}.repeated_int64_wrapper) == 63"))), verifier.Verified)
		assertExact(t, must(t)(v.IsAlwaysTrue(compile(t, env,
			"size(TestAllTypes{repeated_string: ["+as+", dyn(null)]}.repeated_string) == 63"))), verifier.Verified)
	})
}

func TestIsAlwaysTrueLinkageDependentContainerEntryReturnsInconclusive(t *testing.T) {
	paramTable(t, "isAlwaysTrue_linkageDependentContainerEntry_returnsInconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		assertInconclusive(t, must(t)(g.verifier(unchecked).IsAlwaysTrue(ast)), "a counterexample", "unverified protobuf container entry conversions")
		r := must(t)(g.verifier(checked).IsSatisfiable(ast))
		expectStatus(t, r, verifier.Inconclusive)
		expectContains(t, r.Message(), "The CEL runtime couldn't check it:")
	})
}

func TestIsAlwaysTrueNullInProtobufContainerReturnsVerified(t *testing.T) {
	paramTable(t, "isAlwaysTrue_nullInProtobufContainer_returnsVerified", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		assertExact(t, must(t)(g.verifier(unchecked).IsAlwaysTrue(ast)), verifier.Verified)
	})
}

func TestIsAlwaysTrueNullableIntListRepeatedWrapperVerified(t *testing.T) {
	single(t, "isAlwaysTrue_nullableIntListRepeatedWrapper_verified", func(t *testing.T, g *goldenRun) {
		ast := compile(t, javaTestEnv(t), "size(nullable_int_list) <= 5 && nullable_int_list.all(e, e == null)"+
			" ? TestAllTypes{repeated_int64_wrapper: nullable_int_list} == TestAllTypes{} : true")
		assertExact(t, must(t)(g.verifier(checked).IsAlwaysTrue(ast)), verifier.Verified)
	})
}

func TestIsAlwaysTruePrunedAndUnprunedMapEqualityAtUnrollLimitReturnsVerified(t *testing.T) {
	single(t, "isAlwaysTrue_prunedAndUnprunedMapEqualityAtUnrollLimit_returnsVerified", func(t *testing.T, g *goldenRun) {
		ast := compile(t, javaTestEnv(t), "size(dyn_map) == 1 && dyn_map == string_string_map ?"+
			" TestAllTypes{map_string_string: dyn_map} == TestAllTypes{map_string_string: string_string_map} : true")
		v := g.verifier(checked, verifier.ComprehensionUnrollLimit(1))
		assertExact(t, must(t)(v.IsAlwaysTrue(ast)), verifier.Verified)
	})
}

func TestIsAlwaysTrueSymbolicRepeatedFloatReturnsExactViolated(t *testing.T) {
	single(t, "isAlwaysTrue_symbolicRepeatedFloat_returnsExactViolated", func(t *testing.T, g *goldenRun) {
		ast := compile(t, javaTestEnv(t), "size(double_list) == 1"+
			" ? TestAllTypes{repeated_float: double_list}.repeated_float == double_list : true")
		v := g.verifier(checked, verifier.ComprehensionUnrollLimit(1))
		assertExact(t, must(t)(v.IsAlwaysTrue(ast)), verifier.Violated)
	})
}

func TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive(t *testing.T) {
	paramTable(t, "isAlwaysTrue_unverifiedProtobufContainerEntry_returnsInconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		assertInconclusive(t, must(t)(g.verifier(unchecked).IsAlwaysTrue(ast)), "a counterexample", "unverified protobuf container entry conversions")
		assertRuntimeConfirmed(t, must(t)(g.verifier(checked).IsSatisfiable(ast)), verifier.Verified)
	})
}

func TestIsSatisfiableExactFieldPastUnrollLimitReturnsViolated(t *testing.T) {
	paramTable(t, "isSatisfiable_exactFieldPastUnrollLimit_returnsViolated", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		assertExact(t, must(t)(g.verifier(unchecked).IsSatisfiable(ast)), verifier.Violated)
	})
}

func TestIsSatisfiableMapLiteralWithDynMapBeyondBmcLimitInconclusive(t *testing.T) {
	paramTable(t, "isSatisfiable_mapLiteralWithDynMapBeyondBmcLimit_inconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		v := g.verifier(unchecked, verifier.ComprehensionUnrollLimit(1))
		expectStatus(t, must(t)(v.IsSatisfiable(ast)), verifier.Inconclusive)
	})
}

func TestIsSatisfiableNullJSONNumberValueUnsatisfiable(t *testing.T) {
	single(t, "isSatisfiable_nullJsonNumberValue_unsatisfiable", func(t *testing.T, g *goldenRun) {
		ast := compile(t, javaTestEnv(t), "google.protobuf.Value{number_value: dyn(null)} == null")
		assertExact(t, must(t)(g.verifier(checked).IsSatisfiable(ast)), verifier.Violated)
	})
}

func TestIsSatisfiableRuntimeConfirmed(t *testing.T) {
	paramTable(t, "isSatisfiable_runtimeConfirmed", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		assertRuntimeConfirmed(t, must(t)(g.verifier(checked).IsSatisfiable(ast)), verifier.Verified)
	})
}

func TestIsSatisfiableSelectedContainerPastUnrollLimitLiteralReturnsInconclusive(t *testing.T) {
	paramTable(t, "isSatisfiable_selectedContainerPastUnrollLimitLiteral_returnsInconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		v := g.verifier(checked, verifier.Timeout(coverageTimeout))
		assertInconclusive(t, must(t)(v.IsSatisfiable(ast)), "a satisfying input", "lists and maps longer than the unroll limit (5)")
	})
}

func TestIsSatisfiableAnyContainerPastUnrollLimitReturnsInconclusive(t *testing.T) {
	paramTable(t, "isSatisfiable_anyContainerPastUnrollLimit_returnsInconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := extendEnv(t, javaTestEnv(t), cel.Variable("dyn_any_map", cel.MapType(cel.DynType, cel.AnyType)))
		ast := compile(t, env, expr(a))
		v := g.verifierFor(env, verifier.Types(testTypeProvider{env: env, java: "types:CelVerifierZ3ImplTest.CEL"}), unchecked, verifier.Timeout(coverageTimeout))
		assertInconclusive(t, must(t)(v.IsSatisfiable(ast)), "a satisfying input", "lists and maps longer than the unroll limit (5)")
	})
}

func TestIsSatisfiableAnyLiteralUnpackedMessageSelfInequalityReturnsInconclusive(t *testing.T) {
	single(t, "isSatisfiable_anyLiteralUnpackedMessageSelfInequality_returnsInconclusive", func(t *testing.T, g *goldenRun) {
		any := "google.protobuf.Any{type_url: 'type.googleapis.com/cel.expr.conformance.proto3.TestAllTypes', value: by}"
		ast := compile(t, javaTestEnv(t), "type("+any+") == TestAllTypes && "+any+" != "+any)
		assertInconclusive(t, must(t)(g.verifier(unchecked).IsSatisfiable(ast)), "a satisfying input", "unpacking google.protobuf.Any literals")
	})
}

func TestIsSatisfiableTypeVariableMayHoldAnyType(t *testing.T) {
	single(t, "isSatisfiable_typeVariable_mayHoldAnyType", func(t *testing.T, g *goldenRun) {
		ast := compile(t, javaTestEnv(t), "type_var == int")
		expectStatus(t, must(t)(g.verifier(unchecked).IsSatisfiable(ast)), verifier.Verified)
	})
}

func TestIsSatisfiableUnknownOptionalEmptyDynListFieldReturnsViolated(t *testing.T) {
	single(t, "isSatisfiable_unknownOptionalEmptyDynListField_returnsViolated", func(t *testing.T, g *goldenRun) {
		ast := compile(t, javaTestEnv(t), "TestAllTypes{?list_value: opt_dyn_var} == TestAllTypes{single_int64: 1}"+
			" && (dyn_var.exists(e, e == 1) || true)")
		v := g.verifier(checked, verifier.UnknownIdentifiers("opt_dyn_var"))
		assertExact(t, must(t)(v.IsSatisfiable(ast)), verifier.Violated)
	})
}

func TestIsSatisfiableUnverifiedMapPastZeroUnrollLimitReturnsInconclusive(t *testing.T) {
	single(t, "isSatisfiable_unverifiedMapPastZeroUnrollLimit_returnsInconclusive", func(t *testing.T, g *goldenRun) {
		ast := compile(t, javaTestEnv(t), "size(string_dyn_map) == 1 && 'a' in string_dyn_map &&"+
			" type(TestAllTypes{map_string_string: string_dyn_map}.map_string_string['a']) == int")
		v := g.verifier(unchecked, verifier.ComprehensionUnrollLimit(0))
		assertInconclusive(t, must(t)(v.IsSatisfiable(ast)), "a satisfying input", "lists and maps longer than the unroll limit (0)")
	})
}

func TestIsSatisfiableUnverifiedProtobufContainerMultipleSourcesConfirmed(t *testing.T) {
	paramTable(t, "isSatisfiable_unverifiedProtobufContainerMultipleSources_confirmed", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), a["expr"])
		assertInconclusive(t, must(t)(g.verifier(unchecked).IsSatisfiable(ast)), "a satisfying input", a["expectedSources"])
		assertRuntimeConfirmed(t, must(t)(g.verifier(checked).IsSatisfiable(ast)), verifier.Verified)
	})
}

func TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed(t *testing.T) {
	paramTable(t, "isSatisfiable_unverifiedProtobufContainerValueRead_confirmed", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		assertInconclusive(t, must(t)(g.verifier(unchecked, verifier.Timeout(coverageTimeout)).IsSatisfiable(ast)),
			"a satisfying input", "unverified protobuf container entry conversions")
		assertRuntimeConfirmed(t, must(t)(g.verifier(checked, verifier.Timeout(coverageTimeout)).IsSatisfiable(ast)), verifier.Verified)
	})
}

func TestIsSatisfiableUnverifiedTailPastUnrollLimitReturnsInconclusive(t *testing.T) {
	paramTable(t, "isSatisfiable_unverifiedTailPastUnrollLimit_returnsInconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		assertInconclusive(t, must(t)(g.verifier(unchecked).IsSatisfiable(ast)), "a satisfying input", "lists and maps longer than the unroll limit (5)")
		assertRuntimeConfirmed(t, must(t)(g.verifier(checked).IsSatisfiable(ast)), verifier.Verified)
	})
}

func TestIsSatisfiableUnverifiedUnmodeledMessageSelectReportsUnmodeledMessageSource(t *testing.T) {
	paramTable(t, "isSatisfiable_unverifiedUnmodeledMessageSelect_reportsUnmodeledMessageSource", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		r := must(t)(g.verifier(checked).IsSatisfiable(ast))
		expectStatus(t, r, verifier.Inconclusive)
		expectContains(t, r.Reason, "messages of types the type provider doesn't declare")
	})
}

func TestVerifyEquivalenceAnyLiteralDistinctNonUTF8PayloadsReturnsViolated(t *testing.T) {
	single(t, "verifyEquivalence_anyLiteralDistinctNonUtf8Payloads_returnsViolated", func(t *testing.T, g *goldenRun) {
		env := javaTestEnv(t)
		a := compile(t, env, `google.protobuf.Any{type_url: 'type.googleapis.com/google.protobuf.Int64Value', value: b'\x08\x80\x01'}`)
		b := compile(t, env, `google.protobuf.Any{type_url: 'type.googleapis.com/google.protobuf.Int64Value', value: b'\x08\x81\x01'}`)
		assertRuntimeConfirmed(t, must(t)(g.verifier(checked).VerifyEquivalence(a, b)), verifier.Violated)
	})
}

func TestVerifyEquivalenceNullInProtobufContainerNotEquivalentToError(t *testing.T) {
	paramTable(t, "verifyEquivalence_nullInProtobufContainer_notEquivalentToError", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := javaTestEnv(t)
		assertExact(t, must(t)(g.verifier(unchecked).VerifyEquivalence(compile(t, env, expr(a)), compile(t, env, "dyn(1 / 0)"))), verifier.Violated)
	})
}

func TestVerifyEquivalenceOrValueOfNonOptionalWithUnknownAlternativeVerified(t *testing.T) {
	single(t, "verifyEquivalence_orValueOfNonOptionalWithUnknownAlternative_verified", func(t *testing.T, g *goldenRun) {
		env := javaTestEnv(t)
		v := g.verifier(unchecked, verifier.UnknownIdentifiers("unknown_var"))
		r := must(t)(v.VerifyEquivalence(compile(t, env, "dyn(1).orValue(unknown_var)"), compile(t, env, "1 / 0")))
		expectStatus(t, r, verifier.Verified)
	})
}

func TestVerifyEquivalenceUnknownStructEntryNotEquivalentToError(t *testing.T) {
	paramTable(t, "verifyEquivalence_unknownStructEntry_notEquivalentToError", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := javaTestEnv(t)
		v := g.verifier(unchecked, verifier.UnknownIdentifiers("opt_dyn_var", "unknown_var"))
		assertExact(t, must(t)(v.VerifyEquivalence(compile(t, env, a["exprA"]), compile(t, env, a["exprB"]))), verifier.Violated)
	})
}

func TestVerifyEquivalenceUnverifiedLiteralSymmetricWithExactExpressionReturnsVerified(t *testing.T) {
	single(t, "verifyEquivalence_unverifiedLiteral_symmetricWithExactExpression_returnsVerified", func(t *testing.T, g *goldenRun) {
		env := javaTestEnv(t)
		exact := compile(t, env, "!has(string_msg_map.a) || type(string_msg_map.a.single_int64) == int")
		disj := compile(t, env, "test_all_types == TestAllTypes{map_string_string: {'a': dyn(1)}} || true")
		v := g.verifier(unchecked)
		assertExact(t, must(t)(v.VerifyEquivalence(exact, disj)), verifier.Verified)
		assertExact(t, must(t)(v.VerifyEquivalence(disj, exact)), verifier.Verified)
	})
}

func TestVerifyEquivalenceUnverifiedProtobufContainerValueReadReturnsInconclusive(t *testing.T) {
	paramTable(t, "verifyEquivalence_unverifiedProtobufContainerValueRead_returnsInconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := javaTestEnv(t)
		r := must(t)(g.verifier(unchecked).VerifyEquivalence(compile(t, env, expr(a)), compile(t, env, "dyn(1 / 0)")))
		assertInconclusive(t, r, "a divergence", "unverified protobuf container entry conversions")
	})
}
