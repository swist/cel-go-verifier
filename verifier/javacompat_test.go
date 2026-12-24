package verifier_test

import (
	"compress/gzip"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"sync"
	"testing"
	"time"

	"cel.dev/cel-go/cel"
	"cel.dev/cel-go/common"
	"cel.dev/cel-go/common/ast"
	"cel.dev/cel-go/common/operators"
	"cel.dev/cel-go/common/types"
	"cel.dev/cel-go/ext"
	"cel.dev/cel-go/parser"
	proto3pb "cel.dev/expr/conformance/proto3"
	"google.golang.org/protobuf/reflect/protoreflect"

	"github.com/swist/cel-go-verifier/internal/smtdiff"
	"github.com/swist/cel-go-verifier/smt"
	"github.com/swist/cel-go-verifier/smt/z3proc"
	"github.com/swist/cel-go-verifier/verifier"
)

// The tests in this file are ports of cel-java's CelVerifierZ3ImplTest. Each
// case runs the same verification as the Java test, checks the same outcome,
// and compares the solver transcript with the one cel-java produced
// (testdata/golden/java, written by javaref).

var dumpDir = flag.String("dump_transcripts", "", "directory to write the Go solver transcripts to")

var strictGolden = flag.Bool("strict_golden", true, "fail tests whose solver transcript differs from cel-java's")

const goldenDir = "../testdata/golden/java"

// testBackend creates the solver backend of the tests: the z3 executable, or
// libz3 when built with -tags z3cgo.
var (
	testBackend = func() smt.Backend { return z3proc.New() }
	cgoBackend  = false
)

func requireZ3(t testing.TB) {
	t.Helper()
	if !cgoBackend && !z3proc.New().Available() {
		t.Skip("z3 not found; set Z3_PATH")
	}
}

// firstElemMacro mirrors the Java test's custom first_elem receiver macro.
var firstElemMacro = parser.NewReceiverMacro("first_elem", 0,
	func(eh parser.ExprHelper, target ast.Expr, args []ast.Expr) (ast.Expr, *common.Error) {
		return eh.NewComprehension(target, "x", "accu",
			eh.NewLiteral(types.Int(-1)),
			eh.NewCall(operators.Equals, eh.NewIdent("accu"), eh.NewLiteral(types.Int(-1))),
			eh.NewIdent("x"),
			eh.NewIdent("accu")), nil
	})

var (
	envOnce sync.Once
	envVal  *cel.Env
)

// javaTestEnv mirrors CelVerifierZ3ImplTest.CEL.
func javaTestEnv(t testing.TB) *cel.Env {
	envOnce.Do(func() {
		var err error
		envVal, err = cel.NewEnv(javaTestEnvOptions(
			cel.Types(&proto3pb.TestAllTypes{}, &proto3pb.TestAllTypes_NestedMessage{}))...)
		if err != nil {
			panic(err)
		}
	})
	return envVal
}

// javaTestEnvOptions are the declarations of CelVerifierZ3ImplTest.CEL, with
// typesOpt supplying its message types.
func javaTestEnvOptions(typesOpt cel.EnvOption) []cel.EnvOption {
	return []cel.EnvOption{
		cel.Container("cel.expr.conformance.proto3"),
		typesOpt,
		ext.Bindings(), cel.OptionalTypes(), ext.TwoVarComprehensions(), ext.Lists(),
		cel.CrossTypeNumericComparisons(true),
		cel.Macros(cel.StandardMacros...),
		cel.Macros(firstElemMacro),
		cel.Variable("x", cel.IntType),
		cel.Variable("u", cel.UintType),
		cel.Variable("u1", cel.UintType),
		cel.Variable("u2", cel.UintType),
		cel.Variable("d", cel.DoubleType),
		cel.Variable("by", cel.BytesType),
		cel.Variable("y", cel.IntType),
		cel.Variable("a", cel.BoolType),
		cel.Variable("b", cel.BoolType),
		cel.Variable("role", cel.StringType),
		cel.Variable("country", cel.StringType),
		cel.Variable("string_var", cel.StringType),
		cel.Variable("port", cel.IntType),
		cel.Variable("dur", cel.DurationType),
		cel.Variable("ts", cel.TimestampType),
		cel.Variable("request", cel.DynType),
		cel.Variable("unknown_var", cel.DynType),
		cel.Variable("int_list", cel.ListType(cel.IntType)),
		cel.Variable("int_list_2", cel.ListType(cel.IntType)),
		cel.Variable("uint_list", cel.ListType(cel.UintType)),
		cel.Variable("double_list", cel.ListType(cel.DoubleType)),
		cel.Variable("int_int_map", cel.MapType(cel.IntType, cel.IntType)),
		cel.Variable("nested_list", cel.ListType(cel.ListType(cel.IntType))),
		cel.Variable("nested_list_2", cel.ListType(cel.ListType(cel.IntType))),
		cel.Variable("dyn_list", cel.ListType(cel.DynType)),
		cel.Variable("dyn_map", cel.MapType(cel.DynType, cel.DynType)),
		cel.Variable("dyn_int_map", cel.MapType(cel.DynType, cel.IntType)),
		cel.Variable("string_dyn_map", cel.MapType(cel.StringType, cel.DynType)),
		cel.Variable("dyn_var", cel.DynType),
		cel.Variable("dyn_var2", cel.DynType),
		cel.Variable("type_var", cel.TypeType),
		cel.Variable("type_list", cel.ListType(cel.TypeType)),
		cel.Variable("opt_var", cel.OptionalType(cel.IntType)),
		cel.Variable("opt_dyn_var", cel.OptionalType(cel.DynType)),
		cel.Variable("nullable_int", types.NewNullableType(types.IntType)),
		cel.Variable("nullable_int_list", cel.ListType(types.NewNullableType(types.IntType))),
		cel.Variable("string_nullable_int_map", cel.MapType(cel.StringType, types.NewNullableType(types.IntType))),
		cel.Variable("bool_list", cel.ListType(cel.BoolType)),
		cel.Variable("bool_list_2", cel.ListType(cel.BoolType)),
		cel.Variable("string_int_map", cel.MapType(cel.StringType, cel.IntType)),
		cel.Variable("string_string_map", cel.MapType(cel.StringType, cel.StringType)),
		cel.Variable("bytes_val", cel.BytesType),
		cel.Variable("string_int_list_map", cel.MapType(cel.StringType, cel.ListType(cel.IntType))),
		cel.Variable("struct_int_list", cel.ListType(cel.MapType(cel.StringType, cel.IntType))),
		cel.Variable("string_struct_int_map", cel.MapType(cel.StringType, cel.MapType(cel.StringType, cel.IntType))),
		cel.Variable("test_all_types", cel.ObjectType("cel.expr.conformance.proto3.TestAllTypes")),
		cel.Variable("msg_list", cel.ListType(cel.ObjectType("cel.expr.conformance.proto3.TestAllTypes"))),
		cel.Variable("string_msg_map", cel.MapType(cel.StringType, cel.ObjectType("cel.expr.conformance.proto3.TestAllTypes"))),
		cel.Variable("json_val", cel.ObjectType("google.protobuf.Value")),
		cel.Variable("json_list", cel.ObjectType("google.protobuf.ListValue")),
		cel.Variable("json_struct", cel.ObjectType("google.protobuf.Struct")),
	}
}

// testTypeProvider lists the message types in the order cel-java's type
// provider for the same environment does (dumped by javaref).
type testTypeProvider struct {
	env  *cel.Env
	java string
	// files declares the message types' descriptors (default: proto3's TestAllTypes).
	files []protoreflect.FileDescriptor
}

func (p testTypeProvider) StructTypeNames() []string {
	testCases(nil, "")
	var out []string
	for _, n := range javaTypeOrder[p.java] {
		if t, ok := p.env.CELTypeProvider().FindStructType(n); ok && t.Parameters()[0].Kind() == types.StructKind {
			out = append(out, n)
		}
	}
	return out
}

func (p testTypeProvider) proto() *verifier.ProtoTypeProvider {
	files := p.files
	if files == nil {
		files = []protoreflect.FileDescriptor{proto3pb.File_cel_expr_conformance_proto3_test_all_types_proto}
	}
	return verifier.NewProtoTypeProvider(p.env.CELTypeProvider(), files...)
}

func (p testTypeProvider) FieldType(msg, field string) (verifier.FieldInfo, bool) {
	return p.proto().FieldType(msg, field)
}

func (p testTypeProvider) MessageDescriptor(name string) (protoreflect.MessageDescriptor, bool) {
	return p.proto().MessageDescriptor(name)
}

func compile(t testing.TB, env *cel.Env, expr string) *cel.Ast {
	t.Helper()
	a, iss := env.Compile(expr)
	if iss.Err() != nil {
		if msg := fmt.Sprintf("compile %q: %v", expr, iss.Err()); diverges(t, msg) {
			t.SkipNow()
		} else {
			t.Fatal(msg)
		}
	}
	return a
}

// goldenRun runs f with a recording verifier and compares the transcript with cel-java's.
type goldenRun struct {
	t    *testing.T
	rec  *smtdiff.Recorder
	name string
}

func newGoldenRun(t *testing.T, name string) *goldenRun {
	requireZ3(t)
	noteRan(t)
	return &goldenRun{t: t, rec: &smtdiff.Recorder{}, name: name}
}

// uncheckedTests are the cel-java tests that use a verifier that doesn't
// check witnesses with the runtime (UNCHECKED_VERIFIER).
var uncheckedTests = map[string]bool{
	"isAlwaysTrue_blockIndexLiteralPastUnrollLimit_verified":                           true,
	"isAlwaysTrue_boolFunction_verified":                                               true,
	"isAlwaysTrue_customComprehensionWithLoopCondition_inconclusive":                   true,
	"isAlwaysTrue_customStructOptionalFieldUnset_readsAsOptionalNone":                  true,
	"isAlwaysTrue_distinctFunctionSymbols_inconclusive":                                true,
	"isAlwaysTrue_dynMapEqualToLiteral_canonicalizesAbsentKeys":                        true,
	"isAlwaysTrue_dynamicFunctionShortCircuited_violated":                              true,
	"isAlwaysTrue_dynamicFunction_inconclusive":                                        true,
	"isAlwaysTrue_inconclusive":                                                        true,
	"isAlwaysTrue_inconclusive_containsPotentialCounterexample":                        true,
	"isAlwaysTrue_linkageDependentContainerEntry_returnsInconclusive":                  true,
	"isAlwaysTrue_nullInProtobufContainer_returnsVerified":                             true,
	"isAlwaysTrue_nullableIntListRepeatedWrapper_verified":                             true,
	"isAlwaysTrue_strictCustomFunction_errorPropagates":                                true,
	"isAlwaysTrue_symbolicRepeatedFloat_returnsExactViolated":                          true,
	"isAlwaysTrue_unverifiedProtobufContainerEntry_returnsInconclusive":                true,
	"isAlwaysTrue_zeroArityFunctionAndSameNamedVariable_inconclusive":                  true,
	"isSatisfiable_anyLiteralUnpackedMessageSelfInequality_returnsInconclusive":        true,
	"isSatisfiable_approximateIterRangeInMap_inconclusive":                             true,
	"isSatisfiable_approximate_listsApproximationSources":                              true,
	"isSatisfiable_approximate_returnsPotentialSatisfyingInput":                        true,
	"isSatisfiable_customOperatorOverload_inconclusive":                                true,
	"isSatisfiable_exactFieldPastUnrollLimit_returnsViolated":                          true,
	"isSatisfiable_inconclusive":                                                       true,
	"isSatisfiable_mapWithUnusedApproximateIteration_verified":                         true,
	"isSatisfiable_typeVariable_mayHoldAnyType":                                        true,
	"isSatisfiable_uninterpretedFunctions_listsApproximationSources":                   true,
	"isSatisfiable_unverifiedProtobufContainerMultipleSources_confirmed":               true,
	"isSatisfiable_unverifiedTailPastUnrollLimit_returnsInconclusive":                  true,
	"verifyEquivalence_dynComprehensionRange_listedAsApproximationSource":              true,
	"verifyEquivalence_freeVariableIndicesDeduplicated":                                true,
	"verifyEquivalence_identicalFunctionCalls_equivalent":                              true,
	"verifyEquivalence_inconclusive":                                                   true,
	"verifyEquivalence_nullInProtobufContainer_notEquivalentToError":                   true,
	"verifyEquivalence_unverifiedLiteral_symmetricWithExactExpression_returnsVerified": true,
	"verifyEquivalence_unverifiedProtobufContainerValueRead_returnsInconclusive":       true,
}

func (g *goldenRun) verifier(opts ...verifier.Option) *verifier.Verifier {
	env := javaTestEnv(g.t)
	method, _, _ := strings.Cut(strings.TrimPrefix(g.name, z3), "[")
	opts = append([]verifier.Option{
		verifier.Types(testTypeProvider{env: env, java: "types:CelVerifierZ3ImplTest.CEL"}),
		verifier.Recorder(g.rec.Factory()),
		verifier.Backend(testBackend()),
		verifier.EnableCEGAR(!uncheckedTests[method]),
	}, opts...)
	v, err := verifier.New(env, opts...)
	if err != nil {
		g.t.Fatal(err)
	}
	return v
}

// knownDivergences are the cases whose transcripts differ from cel-java's
// because cel-go's environment differs, not because the verifier does.
var knownDivergences = map[string]string{
	z3 + "isAlwaysTrue_emptyTypeProviderExcludesUnwrappedWktAndAstEnum_returnsVerified[type_dyn_var___=_google.protobuf.Int64Value]":                           "cel-go's checker types google.protobuf.Int64Value as the CEL type it unwraps to",
	z3 + "isAlwaysTrue_emptyTypeProviderExcludesUnwrappedWktAndAstEnum_returnsVerified[type_dyn_var___=_google.protobuf.Value]":                                "cel-go's checker types google.protobuf.Value as the CEL type it unwraps to",
	z3 + "isAlwaysTrue_emptyTypeProviderExcludesUnwrappedWktAndAstEnum_returnsVerified[type_dyn_var___=_google.protobuf.ListValue]":                            "cel-go's checker types google.protobuf.ListValue as the CEL type it unwraps to",
	z3 + "isAlwaysTrue_emptyTypeProviderExcludesUnwrappedWktAndAstEnum_returnsVerified[type_dyn_var___=_google.protobuf.Struct]":                               "cel-go's checker types google.protobuf.Struct as the CEL type it unwraps to",
	z3 + "isSatisfiable_unverifiedProtobufContainerMultipleSources_confirmed[2._expr___type_[TestAllTypes_map_string_string____a___dyn_1___.map_stri_fdacafab": "cel-go's lists extension declares sort per element type (list_string_sort), cel-java's generically (list_sort)",
	z3 + "isSatisfiable_unverifiedProtobufContainerValueRead_confirmed[35.int_TestAllTypes_map_string_string____a___dyn_42___.map_string_string[_a_]__==_42]":  "cel-go's stdlib has int(duration), which cel-java's lacks",
	z3 + "isSatisfiable_failure[DYN_OPTIONAL_VALUE_OUT_OF_RANGE]":                                                                                              "cel-go's checker types dyn_var.value() as int and resolves `< 0u` to less_int64_uint64 only",
	z3 + "isAlwaysTrue_success[TYPE_AXIOM_OPTIONAL]":                                                         "cel-go's checker types the optional_type identifier as type(optional_type(dyn)), cel-java as type(optional_type(int))",
	z3 + "isAlwaysTrue_violation_returnsFalse[UNINTERPRETED_CONVERSION_CAN_ERROR_INT]":                       "cel-go's stdlib has int(duration), which cel-java's lacks",
	z3 + "isSatisfiable_approximate_listsApproximationSources[APPROXIMATE_FUNCTION_OF_APPROXIMATE_ARGUMENT]": "cel-go's stdlib has int(duration), which cel-java's lacks",
	z3 + "isSatisfiable_failure[INT_CONVERSION_REJECTS_DYN_LIST]":                                            "cel-go's stdlib has int(duration), which cel-java's lacks",
	z3 + "isSatisfiable_failure[ANY_TIMESTAMP_OUT_OF_INSTANT_RANGE]":                                         "cel-go's stdlib has int(duration), which cel-java's lacks",
	z3 + "isSatisfiable_failure[TYPE_EQUALS_STRUCT]":                                                         "cel-go's checker types google.protobuf.Struct as type(map(string, dyn))",
}

// procDivergences differ only with the z3 process backend: Z3's simplifier
// orders arguments by term creation, which only the cgo backend reproduces.
var procDivergences = map[string]string{
	z3 + "isAlwaysTrue_selectedContainerRoundTrips_isExact[2._expr___size_test_all_types.map_int32_int64___=_2___TestAllTypes_map_int32_int64__test__939b6f61":                      "simplifier argument order",
	z3 + "isAlwaysTrue_selectedContainerRoundTrips_isExact[3._expr___size_test_all_types.map_bool_int32___=_2___TestAllTypes_map_bool_int32__test_al_f8a92eb5":                      "simplifier argument order",
	z3 + "isAlwaysTrue_nullInProtobufContainer_returnsVerified[__type_dyn_var__==_int____dyn_var_==_1_____TestAllTypes_map_bool_int64_wrapper___dyn_var__null___==_TestAllTypes__]": "simplifier argument order",
	z3 + "isSatisfiable_unverifiedProtobufContainerMultipleSources_confirmed[9._expr_____a___TestAllTypes_map_string_string____a___dyn_[1.0]___.map__ad3f6fef":                      "simplifier argument order",
	z3 + "isAlwaysTrue_success[MAP_LITERAL_SINGLE_VARIABLE_KEY_LIST_VALUE]":                                                                                                         "simplifier argument order",
	z3 + "isAlwaysTrue_success[MAP_LITERAL_WITH_VARIABLE_KEY_EQ]":                                                                                                                   "simplifier argument order",
	z3 + "isAlwaysTrue_violation_returnsFalse[OPTIONAL_MAP_ENTRY_DYN_VAR_TYPE_MISMATCH]":                                                                                            "simplifier argument order",
}

var goldenStats struct {
	sync.Mutex
	matched, mismatched, modelDependent, missing int
	compared                                     map[string]bool
}

// reportUncompared lists the cel-java goldens no test compared, after a run of all tests.
func reportUncompared() {
	if f := flag.Lookup("test.run"); f == nil || f.Value.String() != "" {
		return
	}
	entries, err := os.ReadDir(goldenDir)
	if err != nil {
		return
	}
	methods := map[string]int{}
	n := 0
	for _, e := range entries {
		name := strings.TrimSuffix(e.Name(), ".smt2.gz")
		if !strings.HasPrefix(name, z3) || goldenStats.compared[name] {
			continue
		}
		n++
		method, _, _ := strings.Cut(strings.TrimPrefix(name, z3), "[")
		methods[method]++
	}
	if n == 0 {
		return
	}
	var lines []string
	for m, k := range methods {
		lines = append(lines, fmt.Sprintf("  %s (%d)", m, k))
	}
	sort.Strings(lines)
	println("goldens no test compared:", n)
	println(strings.Join(lines, "\n"))
}

func (g *goldenRun) check() {
	t := g.t
	t.Helper()
	if *dumpDir != "" {
		_ = os.WriteFile(filepath.Join(*dumpDir, g.name+".smt2"), []byte(g.rec.String()), 0o644)
	}
	goldenStats.Lock()
	goldenStats.compared[g.name] = true
	goldenStats.Unlock()
	path := filepath.Join(goldenDir, g.name+".smt2.gz")
	f, err := os.Open(path)
	if err != nil {
		goldenStats.Lock()
		goldenStats.missing++
		goldenStats.Unlock()
		t.Logf("no golden %s", path)
		return
	}
	defer f.Close()
	zr, err := gzip.NewReader(f)
	if err != nil {
		t.Fatal(err)
	}
	want, err := io.ReadAll(zr)
	if err != nil {
		t.Fatal(err)
	}
	c := smtdiff.New()
	wq, err := c.Parse(string(want))
	if err != nil {
		t.Fatalf("parsing golden: %v", err)
	}
	gq, err := c.Parse(g.rec.String())
	if err != nil {
		t.Fatalf("parsing transcript: %v", err)
	}
	if d := c.Diff(wq, gq); d != "" {
		if c.ModelDependent(wq, gq) {
			// Everything up to Z3's first model matched; what follows
			// depends on which model Z3 picked. The test's own
			// assertions still check the verdict.
			goldenStats.Lock()
			goldenStats.modelDependent++
			goldenStats.Unlock()
			t.Logf("transcript diverges from cel-java after a model: %s", d)
			return
		}
		if *dumpDir != "" {
			if w, gt, ok := c.FirstDiff(wq, gq); ok {
				_ = os.WriteFile(filepath.Join(*dumpDir, g.name+".want.txt"), []byte(c.RenderPretty(w)), 0o644)
				_ = os.WriteFile(filepath.Join(*dumpDir, g.name+".got.txt"), []byte(c.RenderPretty(gt)), 0o644)
			}
		}
		goldenStats.Lock()
		goldenStats.mismatched++
		goldenStats.Unlock()
		reason, known := knownDivergences[g.name]
		if !known && !cgoBackend {
			reason, known = procDivergences[g.name]
		}
		if known {
			t.Logf("transcript differs from cel-java as expected (%s): %s", reason, d)
			return
		}
		if *strictGolden {
			t.Errorf("transcript differs from cel-java (%s): %s", path, d)
		} else {
			t.Logf("transcript differs from cel-java (%s): %s", path, d)
		}
		return
	}
	goldenStats.Lock()
	goldenStats.matched++
	goldenStats.Unlock()
}

func TestMain(m *testing.M) {
	flag.Parse()
	goldenStats.compared = map[string]bool{}
	code := m.Run()
	reportUncompared()
	if code == 0 {
		code = reportStaleDivergences()
	}
	if goldenStats.matched+goldenStats.mismatched+goldenStats.modelDependent+goldenStats.missing > 0 {
		println("golden transcripts: matched", goldenStats.matched, "model-dependent", goldenStats.modelDependent,
			"mismatched", goldenStats.mismatched, "missing", goldenStats.missing)
	}
	os.Exit(code)
}

// testCases loads a parameterized test case table dumped from cel-java.
func testCases(t testing.TB, enum string) []map[string]any {
	casesOnce.Do(func() {
		b, err := os.ReadFile("../testdata/golden/testcases.json")
		if err != nil {
			panic(err)
		}
		var raw map[string]json.RawMessage
		if err := json.Unmarshal(b, &raw); err != nil {
			panic(err)
		}
		allCases = map[string][]map[string]any{}
		javaTypeOrder = map[string][]string{}
		for k, v := range raw {
			if strings.HasPrefix(k, "types:") {
				var names []string
				_ = json.Unmarshal(v, &names)
				javaTypeOrder[k] = names
				continue
			}
			var cs []map[string]any
			if err := json.Unmarshal(v, &cs); err != nil {
				panic(err)
			}
			allCases[k] = cs
		}
	})
	if t == nil {
		return nil
	}
	t.Helper()
	cs, ok := allCases[enum]
	if !ok {
		t.Fatalf("no test cases %s", enum)
	}
	return cs
}

var (
	casesOnce     sync.Once
	allCases      map[string][]map[string]any
	javaTypeOrder map[string][]string
)

func str(c map[string]any, k string) string { s, _ := c[k].(string); return s }

func strs(c map[string]any, k string) []string {
	var out []string
	for _, v := range c[k].([]any) {
		out = append(out, v.(string))
	}
	return out
}

func expectStatus(t *testing.T, r verifier.Result, want verifier.Status) {
	t.Helper()
	if r.Status != want {
		if msg := fmt.Sprintf("status = %v, want %v; message: %s", r.Status, want, r.Message()); !diverges(t, msg) {
			t.Error(msg)
		}
	}
}

func expectFragments(t *testing.T, r verifier.Result, fragments []string) {
	t.Helper()
	for _, f := range fragments {
		if !javaContainsMatch(f, r.Message()) {
			if msg := fmt.Sprintf("message %q doesn't match %q", r.Message(), f); !diverges(t, msg) {
				t.Error(msg)
			}
		}
	}
}

// javaContainsMatch is Truth's containsMatch: a Java regex search. RE2 lacks
// lookahead, so a trailing negative lookahead (?!...) is checked by hand.
func javaContainsMatch(pattern, s string) bool {
	if i := strings.Index(pattern, "(?!"); i >= 0 && strings.HasSuffix(pattern, ")") {
		prefix := regexp.MustCompile(pattern[:i])
		not := regexp.MustCompile("^(?:" + pattern[i+3:len(pattern)-1] + ")")
		for _, m := range prefix.FindAllStringIndex(s, -1) {
			if !not.MatchString(s[m[1]:]) {
				return true
			}
		}
		return false
	}
	return regexp.MustCompile(pattern).MatchString(s)
}

const z3 = "CelVerifierZ3ImplTest."

// runTable runs fn for each case of a table, as subtests named like the Java parameterized tests.
func runTable(t *testing.T, enum, method string, fn func(t *testing.T, g *goldenRun, c map[string]any)) {
	for _, c := range testCases(t, z3[:len(z3)-1]+"."+enum) {
		c := c
		name := str(c, "name")
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			g := newGoldenRun(t, z3+method+"["+name+"]")
			fn(t, g, c)
			g.check()
		})
	}
}

func TestIsSatisfiableSuccess(t *testing.T) {
	runTable(t, "IsSatisfiableTestCase", "isSatisfiable_success", func(t *testing.T, g *goldenRun, c map[string]any) {
		r, err := g.verifier().IsSatisfiable(compile(t, javaTestEnv(t), str(c, "expr")))
		if err != nil {
			t.Fatal(err)
		}
		expectStatus(t, r, verifier.Verified)
		expectFragments(t, r, strs(c, "expectedFragments"))
	})
}

func TestIsSatisfiableInconclusive(t *testing.T) {
	runTable(t, "IsSatisfiableInconclusiveTestCase", "isSatisfiable_inconclusive", func(t *testing.T, g *goldenRun, c map[string]any) {
		r, err := g.verifier().IsSatisfiable(compile(t, javaTestEnv(t), str(c, "expr")))
		if err != nil {
			t.Fatal(err)
		}
		expectStatus(t, r, verifier.Inconclusive)
	})
}

func TestIsSatisfiableFailure(t *testing.T) {
	runTable(t, "IsUnsatisfiableTestCase", "isSatisfiable_failure", func(t *testing.T, g *goldenRun, c map[string]any) {
		r, err := g.verifier().IsSatisfiable(compile(t, javaTestEnv(t), str(c, "expr")))
		if err != nil {
			t.Fatal(err)
		}
		expectStatus(t, r, verifier.Violated)
	})
}

func TestIsAlwaysTrueSuccess(t *testing.T) {
	runTable(t, "IsAlwaysTrueTestCase", "isAlwaysTrue_success", func(t *testing.T, g *goldenRun, c map[string]any) {
		r, err := g.verifier().IsAlwaysTrue(compile(t, javaTestEnv(t), str(c, "expr")))
		if err != nil {
			t.Fatal(err)
		}
		expectStatus(t, r, verifier.Verified)
	})
}

func TestIsAlwaysTrueViolation(t *testing.T) {
	runTable(t, "IsAlwaysTrueViolationTestCase", "isAlwaysTrue_violation_returnsFalse", func(t *testing.T, g *goldenRun, c map[string]any) {
		r, err := g.verifier().IsAlwaysTrue(compile(t, javaTestEnv(t), str(c, "expr")))
		if err != nil {
			t.Fatal(err)
		}
		expectStatus(t, r, verifier.Violated)
		expectFragments(t, r, strs(c, "expectedFragments"))
	})
}

func TestIsAlwaysTrueInconclusive(t *testing.T) {
	runTable(t, "IsInconclusiveTestCase", "isAlwaysTrue_inconclusive", func(t *testing.T, g *goldenRun, c map[string]any) {
		r, err := g.verifier().IsAlwaysTrue(compile(t, javaTestEnv(t), str(c, "expr")))
		if err != nil {
			t.Fatal(err)
		}
		expectStatus(t, r, verifier.Inconclusive)
	})
}

func TestVerifyEquivalenceSuccess(t *testing.T) {
	runTable(t, "EquivalenceTestCase", "verifyEquivalence_success", func(t *testing.T, g *goldenRun, c map[string]any) {
		env := javaTestEnv(t)
		r, err := g.verifier().VerifyEquivalence(compile(t, env, str(c, "exprA")), compile(t, env, str(c, "exprB")))
		if err != nil {
			t.Fatal(err)
		}
		expectStatus(t, r, verifier.Verified)
	})
}

func TestVerifyEquivalenceViolation(t *testing.T) {
	runTable(t, "EquivalenceViolationTestCase", "verifyEquivalence_violation_returnsFalse", func(t *testing.T, g *goldenRun, c map[string]any) {
		env := javaTestEnv(t)
		r, err := g.verifier().VerifyEquivalence(compile(t, env, str(c, "exprA")), compile(t, env, str(c, "exprB")))
		if err != nil {
			t.Fatal(err)
		}
		expectStatus(t, r, verifier.Violated)
	})
}

func TestVerifyEquivalenceInconclusive(t *testing.T) {
	runTable(t, "EquivalenceInconclusiveTestCase", "verifyEquivalence_inconclusive", func(t *testing.T, g *goldenRun, c map[string]any) {
		env := javaTestEnv(t)
		r, err := g.verifier().VerifyEquivalence(compile(t, env, str(c, "exprA")), compile(t, env, str(c, "exprB")))
		if err != nil {
			t.Fatal(err)
		}
		expectStatus(t, r, verifier.Inconclusive)
	})
}

func TestVerifyImplicationVerified(t *testing.T) {
	runTable(t, "HoldingImplicationTestCase", "verifyImplication_verified", func(t *testing.T, g *goldenRun, c map[string]any) {
		env := javaTestEnv(t)
		r, err := g.verifier().VerifyImplication(compile(t, env, str(c, "assume")), compile(t, env, str(c, "assertion")), nil, "Implication")
		if err != nil {
			t.Fatal(err)
		}
		expectStatus(t, r, verifier.Verified)
	})
}

var _ = strings.Contains
var _ = time.Second
