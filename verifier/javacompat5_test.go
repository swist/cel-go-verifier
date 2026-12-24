package verifier_test

import (
	"sort"
	"strings"
	"testing"

	"cel.dev/cel-go/cel"
	"cel.dev/cel-go/common/types"
	"cel.dev/cel-go/common/types/ref"
	"cel.dev/cel-go/ext"
	proto2pb "cel.dev/expr/conformance/proto2"
	proto3pb "cel.dev/expr/conformance/proto3"
	"google.golang.org/protobuf/reflect/protoreflect"

	"github.com/swist/cel-go-verifier/smt"
	"github.com/swist/cel-go-verifier/verifier"
)

// Mirrors of the CelVerifierZ3ImplTest methods that use environments other
// than CEL: custom struct types, proto2 and the `zero` function.

// verifierWith creates a recording verifier for env, whose message types
// follow the order cel-java's type provider for the named environment has.
func (g *goldenRun) verifierWith(env *cel.Env, java string, files []protoreflect.FileDescriptor, opts ...verifier.Option) *verifier.Verifier {
	tp := testTypeProvider{env: env, java: "types:CelVerifierZ3ImplTest." + java, files: files}
	return g.verifierFor(env, append([]verifier.Option{verifier.Types(tp)}, opts...)...)
}

// structTypes is a cel-go type provider that adds struct types to a base
// provider, like cel-java's StructType in a CombinedCelTypeProvider. The
// runtime can't create them.
type structTypes struct {
	types.Provider
	fields map[string]map[string]*types.Type
	order  []string
}

func newStructTypes(base types.Provider) *structTypes {
	return &structTypes{Provider: base, fields: map[string]map[string]*types.Type{}}
}

func (p *structTypes) add(name string, fields map[string]*types.Type) *structTypes {
	p.fields[name] = fields
	p.order = append(p.order, name)
	return p
}

func (p *structTypes) FindStructType(name string) (*types.Type, bool) {
	if _, ok := p.fields[name]; ok {
		return types.NewTypeTypeWithParam(types.NewObjectType(name)), true
	}
	if p.Provider == nil {
		return nil, false
	}
	return p.Provider.FindStructType(name)
}

func (p *structTypes) FindStructFieldNames(name string) ([]string, bool) {
	if fs, ok := p.fields[name]; ok {
		var names []string
		for n := range fs {
			names = append(names, n)
		}
		sort.Strings(names)
		return names, true
	}
	if p.Provider == nil {
		return nil, false
	}
	return p.Provider.FindStructFieldNames(name)
}

func (p *structTypes) FindStructFieldType(name, field string) (*types.FieldType, bool) {
	if fs, ok := p.fields[name]; ok {
		t, ok := fs[field]
		if !ok {
			return nil, false
		}
		return &types.FieldType{Type: t}, true
	}
	if p.Provider == nil {
		return nil, false
	}
	return p.Provider.FindStructFieldType(name, field)
}

func (p *structTypes) EnumValue(name string) ref.Val {
	if p.Provider == nil {
		return types.NewErr("unknown enum %s", name)
	}
	return p.Provider.EnumValue(name)
}

func (p *structTypes) FindIdent(name string) (ref.Val, bool) {
	if p.Provider == nil {
		return nil, false
	}
	return p.Provider.FindIdent(name)
}

func (p *structTypes) NewValue(name string, fields map[string]ref.Val) ref.Val {
	if _, ok := p.fields[name]; ok || p.Provider == nil {
		return types.NewErr("the runtime can't create %s", name)
	}
	return p.Provider.NewValue(name, fields)
}

// RegisterDescriptor and RegisterType register protobuf types with the base registry.
func (p *structTypes) RegisterDescriptor(fd protoreflect.FileDescriptor) error {
	return p.Provider.(*types.Registry).RegisterDescriptor(fd)
}

func (p *structTypes) RegisterType(ts ...ref.Type) error {
	return p.Provider.(*types.Registry).RegisterType(ts...)
}

// StructTypeNames and FieldType make it a verifier.TypeProvider of its own
// struct types, like celWithTypes's provider.
func (p *structTypes) StructTypeNames() []string { return p.order }

func (p *structTypes) FieldType(msg, field string) (verifier.FieldInfo, bool) {
	t, ok := p.fields[msg][field]
	return verifier.FieldInfo{Type: t}, ok
}

func customMsg() map[string]*types.Type {
	return map[string]*types.Type{
		"bool_f":     types.BoolType,
		"dyn_f":      types.DynType,
		"dyn_list_f": types.NewListType(types.DynType),
		"dyn_map_f":  types.NewMapType(types.StringType, types.DynType),
		"msg_f":      types.NewObjectType("custom.Msg"),
		"opt":        types.NewOptionalType(types.IntType),
	}
}

// customMsgEnv is CEL_WITH_CUSTOM_MSG: CEL with the custom.Msg struct type.
func customMsgEnv(t testing.TB) *cel.Env {
	reg, err := types.NewRegistry(&proto3pb.TestAllTypes{}, &proto3pb.TestAllTypes_NestedMessage{})
	if err != nil {
		t.Fatal(err)
	}
	p := newStructTypes(reg).add("custom.Msg", customMsg())
	env, err := cel.NewEnv(javaTestEnvOptions(cel.Lib(providerLib{p, reg}))...)
	if err != nil {
		t.Fatal(err)
	}
	return env
}

type providerLib struct {
	p   types.Provider
	reg *types.Registry
}

func (l providerLib) CompileOptions() []cel.EnvOption {
	return []cel.EnvOption{cel.CustomTypeAdapter(l.reg), cel.CustomTypeProvider(l.p)}
}
func (l providerLib) ProgramOptions() []cel.ProgramOption { return nil }

func (g *goldenRun) customMsgVerifier(env *cel.Env, opts ...verifier.Option) *verifier.Verifier {
	return g.verifierWith(env, "CEL_WITH_CUSTOM_MSG", nil, append([]verifier.Option{unchecked}, opts...)...)
}

// celWithTypes is CelVerifierZ3ImplTest.celWithTypes: standard macros and
// the given struct types, without protobuf messages.
func celWithTypes(t testing.TB, p *structTypes, opts ...cel.EnvOption) (*cel.Env, *structTypes) {
	t.Helper()
	if p == nil {
		p = newStructTypes(nil)
	}
	reg, err := types.NewRegistry()
	if err != nil {
		t.Fatal(err)
	}
	p.Provider = reg
	return newEnv(t, append([]cel.EnvOption{cel.Lib(providerLib{p, reg})}, opts...)...), p
}

func TestCustomStructDynFieldContainerLiteralReturnsInconclusive(t *testing.T) {
	paramTable(t, "customStructDynFieldContainerLiteral_returnsInconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := customMsgEnv(t)
		ast := compile(t, env, expr(a))
		v := g.customMsgVerifier(env)
		expectStatus(t, must(t)(v.IsAlwaysTrue(ast)), verifier.Inconclusive)
		expectStatus(t, must(t)(v.IsSatisfiable(ast)), verifier.Inconclusive)
	})
}

func TestIsAlwaysTrueCustomStructInProtoEnvReturnsVerified(t *testing.T) {
	paramTable(t, "isAlwaysTrue_customStructInProtoEnv_returnsVerified", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := customMsgEnv(t)
		assertExact(t, must(t)(g.customMsgVerifier(env).IsAlwaysTrue(compile(t, env, expr(a)))), verifier.Verified)
	})
}

func TestIsAlwaysTrueCustomStructOptionalFieldUnsetReadsAsOptionalNone(t *testing.T) {
	single(t, "isAlwaysTrue_customStructOptionalFieldUnset_readsAsOptionalNone", func(t *testing.T, g *goldenRun) {
		env := customMsgEnv(t)
		r := must(t)(g.customMsgVerifier(env, checked).IsAlwaysTrue(compile(t, env, "custom.Msg{}.opt == optional.none()")))
		assertExact(t, r, verifier.Verified)
	})
}

func TestIsAlwaysTrueCustomStructUnmodeledPresenceInconclusive(t *testing.T) {
	paramTable(t, "isAlwaysTrue_customStructUnmodeledPresence_inconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := customMsgEnv(t)
		r := must(t)(g.customMsgVerifier(env).IsAlwaysTrue(compile(t, env, expr(a))))
		assertInconclusive(t, r, "a counterexample", "field presence of struct types")
	})
}

func TestIsSatisfiableCustomStructAbsentOptionalEntrySkipsPresenceApproximation(t *testing.T) {
	single(t, "isSatisfiable_customStructAbsentOptionalEntry_skipsPresenceApproximation", func(t *testing.T, g *goldenRun) {
		env := customMsgEnv(t)
		r := must(t)(g.customMsgVerifier(env).IsSatisfiable(compile(t, env, "custom.Msg{?bool_f: optional.none()} == custom.Msg{} && int(string_var) == 5")))
		assertInconclusive(t, r, "a satisfying input", "calls to `int`")
	})
}

func TestIsSatisfiableCustomStructDynListPreservedReturnsViolated(t *testing.T) {
	single(t, "isSatisfiable_customStructDynListPreserved_returnsViolated", func(t *testing.T, g *goldenRun) {
		env := customMsgEnv(t)
		r := must(t)(g.customMsgVerifier(env).IsSatisfiable(compile(t, env, "cel.bind(m, custom.Msg{dyn_f: [b'a']}, has(m.dyn_f) && m.dyn_f != [b'a'])")))
		assertExact(t, r, verifier.Violated)
	})
}

func TestIsSatisfiableCustomStructNonDefaultScalarReturnsVerified(t *testing.T) {
	single(t, "isSatisfiable_customStructNonDefaultScalar_returnsVerified", func(t *testing.T, g *goldenRun) {
		env := customMsgEnv(t)
		r := must(t)(g.customMsgVerifier(env).IsSatisfiable(compile(t, env, "has(custom.Msg{bool_f: x > 0}.bool_f)")))
		assertExact(t, r, verifier.Verified)
		var x int64
		if r.Witness != nil {
			if v, ok := r.Witness.Variables["x"]; ok && v.Value != nil {
				x, _ = v.Value.Value().(int64)
			}
		}
		if x <= 0 {
			t.Errorf("witness x = %d, want > 0", x)
		}
	})
}

func TestIsSatisfiableCustomStructUnmodeledPresenceInconclusive(t *testing.T) {
	single(t, "isSatisfiable_customStructUnmodeledPresence_inconclusive", func(t *testing.T, g *goldenRun) {
		env := customMsgEnv(t)
		r := must(t)(g.customMsgVerifier(env).IsSatisfiable(compile(t, env, "has(custom.Msg{bool_f: false}.bool_f)")))
		assertInconclusive(t, r, "a satisfying input", "field presence of struct types")
	})
}

func TestIsSatisfiableCustomStructSchemaKeysDoNotCollideAcrossTypes(t *testing.T) {
	single(t, "isSatisfiable_customStructSchemaKeys_doNotCollideAcrossTypes", func(t *testing.T, g *goldenRun) {
		env, p := celWithTypes(t, newStructTypes(nil).
			add("custom.Msg", map[string]*types.Type{"a.b": types.BoolType}).
			add("custom.Msg.a", map[string]*types.Type{"b": types.BoolType}))
		ast := compile(t, env, "(custom.Msg{`a.b`: false} == custom.Msg{}) && !(custom.Msg.a{b: false} == custom.Msg.a{})")
		r := must(t)(g.verifierFor(env, verifier.Types(p)).IsSatisfiable(ast))
		assertInconclusive(t, r, "a satisfying input", "field presence of struct types")
	})
}

func TestIsSatisfiableCustomStructTypeSelectDoesNotApplyProtoFieldWidth(t *testing.T) {
	single(t, "isSatisfiable_customStructTypeSelect_doesNotApplyProtoFieldWidth", func(t *testing.T, g *goldenRun) {
		env, p := celWithTypes(t, newStructTypes(nil).add("custom.Msg", map[string]*types.Type{"single_int32": types.IntType}),
			cel.Variable("custom_msg", cel.ObjectType("custom.Msg")))
		r := must(t)(g.verifierFor(env, verifier.Types(p)).IsSatisfiable(compile(t, env, "custom_msg.single_int32 == 2147483648")))
		assertExact(t, r, verifier.Verified)
	})
}

func TestIsAlwaysTrueNonProtoStructInvalidFieldViolated(t *testing.T) {
	paramTable(t, "isAlwaysTrue_nonProtoStructInvalidField_violated", func(t *testing.T, g *goldenRun, a map[string]string) {
		env, p := celWithTypes(t, newStructTypes(nil).add("custom.Msg", map[string]*types.Type{
			"ts":   types.TimestampType,
			"sub":  types.NewObjectType("custom.Msg"),
			"xs":   types.NewListType(types.IntType),
			"flag": types.BoolType,
		}))
		r := must(t)(g.verifierFor(env, verifier.Types(p)).IsAlwaysTrue(compile(t, env, expr(a))))
		assertExact(t, r, verifier.Violated)
	})
}

func TestIsAlwaysTrueEmptyTypeProviderExcludesUnwrappedWktAndAstEnumReturnsVerified(t *testing.T) {
	paramTable(t, "isAlwaysTrue_emptyTypeProviderExcludesUnwrappedWktAndAstEnum_returnsVerified", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		env, p := celWithTypes(t, nil)
		assertExact(t, must(t)(g.verifierFor(env, verifier.Types(p), checked).IsAlwaysTrue(ast)), verifier.Verified)
	})
}

func TestIsAlwaysTrueUnmodeledMessageHasOrOptionalSelectReturnsInconclusive(t *testing.T) {
	paramTable(t, "isAlwaysTrue_unmodeledMessageHasOrOptionalSelect_returnsInconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		ast := compile(t, javaTestEnv(t), expr(a))
		env, p := celWithTypes(t, nil)
		r := must(t)(g.verifierFor(env, verifier.Types(p)).IsAlwaysTrue(ast))
		assertInconclusive(t, r, "a counterexample", "messages of types the type provider doesn't declare")
	})
}

func TestIsAlwaysTrueCompilerOnlyCelConfigsReturnsVerified(t *testing.T) {
	for _, name := range []string{"PLANNER_LEGACY", "STANDARD_CEL_VALUE"} {
		t.Run(name, func(t *testing.T) {
			g := newGoldenRun(t, z3+"isAlwaysTrue_compilerOnlyCelConfigs_returnsVerified["+name+"]")
			env := newEnv(t, cel.Container("cel.expr.conformance.proto3"), cel.Types(&proto3pb.TestAllTypes{}), cel.Variable("x", cel.IntType))
			ast := compile(t, env, "(x > 0 || x <= 0) && has(TestAllTypes{oneof_bool: false}.oneof_bool) && TestAllTypes{single_int64: 1}.single_int64 == 1")
			assertExact(t, must(t)(g.verifierFor(env).IsAlwaysTrue(ast)), verifier.Verified)
			g.check()
		})
	}
}

// proto2Env is PROTO2_CEL.
func proto2Env(t testing.TB) *cel.Env {
	return newEnv(t,
		cel.Container("cel.expr.conformance.proto2"),
		ext.Protos(),
		cel.OptionalTypes(),
		cel.Types(&proto2pb.TestAllTypes{}),
		cel.TypeDescs(proto2pb.File_cel_expr_conformance_proto2_test_all_types_extensions_proto),
		cel.Variable("x", cel.IntType),
		cel.Variable("dyn_var", cel.DynType),
		cel.Variable("test_all_types", cel.ObjectType("cel.expr.conformance.proto2.TestAllTypes")),
	)
}

func (g *goldenRun) proto2Verifier(env *cel.Env, opts ...verifier.Option) *verifier.Verifier {
	return g.verifierWith(env, "PROTO2_CEL",
		[]protoreflect.FileDescriptor{proto2pb.File_cel_expr_conformance_proto2_test_all_types_extensions_proto}, opts...)
}

func TestIsAlwaysTrueProto2FieldsAndExtensionsIsExact(t *testing.T) {
	paramTable(t, "isAlwaysTrue_proto2FieldsAndExtensions_isExact", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := proto2Env(t)
		assertExact(t, must(t)(g.proto2Verifier(env, checked).IsAlwaysTrue(compile(t, env, a["expr"]))), parseStatus(t, a["expected"]))
	})
}

func TestIsAlwaysTrueProto2ExtensionFieldOfOtherKindReturnsViolated(t *testing.T) {
	single(t, "isAlwaysTrue_proto2ExtensionFieldOfOtherKind_returnsViolated", func(t *testing.T, g *goldenRun) {
		env := proto2Env(t)
		r := must(t)(g.proto2Verifier(env, checked).IsAlwaysTrue(compile(t, env,
			"dyn_var != 1.5 || !(TestAllTypes{`cel.expr.conformance.proto2.int32_ext`: dyn_var} == TestAllTypes{})")))
		assertExact(t, r, verifier.Violated)
		expectContains(t, r.Message(), "dyn_var = 1.5")
	})
}

func TestIsAlwaysTrueProto2UnknownClosedEnumValueInconclusive(t *testing.T) {
	paramTable(t, "isAlwaysTrue_proto2UnknownClosedEnumValue_inconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := proto2Env(t)
		r := must(t)(g.proto2Verifier(env, unchecked).IsAlwaysTrue(compile(t, env, expr(a))))
		assertInconclusive(t, r, "a counterexample", "unknown values for closed protobuf enum fields")
	})
}

func TestIsAlwaysTrueInSelectedProto2ClosedEnumPastUnrollLimitReturnsInconclusive(t *testing.T) {
	single(t, "isAlwaysTrue_inSelectedProto2ClosedEnumPastUnrollLimit_returnsInconclusive", func(t *testing.T, g *goldenRun) {
		env := proto2Env(t)
		r := must(t)(g.proto2Verifier(env, checked).IsAlwaysTrue(compile(t, env, "!(2147483648 in test_all_types.repeated_nested_enum)")))
		expectStatus(t, r, verifier.Inconclusive)
		expectContains(t, r.Reason, "lists and maps longer than the unroll limit (5)")
	})
}

func TestIsSatisfiableProto2DynamicAndOptionalExtensionReadReturnsVerified(t *testing.T) {
	paramTable(t, "isSatisfiable_proto2DynamicAndOptionalExtensionRead_returnsVerified", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := proto2Env(t)
		assertExact(t, must(t)(g.proto2Verifier(env, checked).IsSatisfiable(compile(t, env, expr(a)))), verifier.Verified)
	})
}

func TestIsSatisfiableProto2KnownClosedEnumSelectReturnsVerified(t *testing.T) {
	single(t, "isSatisfiable_proto2KnownClosedEnumSelect_returnsVerified", func(t *testing.T, g *goldenRun) {
		env := proto2Env(t)
		assertExact(t, must(t)(g.proto2Verifier(env, unchecked).IsSatisfiable(compile(t, env, "test_all_types.standalone_enum == 1"))), verifier.Verified)
	})
}

func TestIsSatisfiableProto2UnknownClosedEnumValueInconclusive(t *testing.T) {
	paramTable(t, "isSatisfiable_proto2UnknownClosedEnumValue_inconclusive", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := proto2Env(t)
		r := must(t)(g.proto2Verifier(env, unchecked).IsSatisfiable(compile(t, env, expr(a))))
		assertInconclusive(t, r, "a satisfying input", "unknown values for closed protobuf enum fields")
	})
}

func TestVerifyEquivalenceProto2ClosedEnumCrossFieldNotEquivalentInconclusive(t *testing.T) {
	single(t, "verifyEquivalence_proto2ClosedEnumCrossFieldNotEquivalent_inconclusive", func(t *testing.T, g *goldenRun) {
		env := proto2Env(t)
		r := must(t)(g.proto2Verifier(env, unchecked).VerifyEquivalence(
			compile(t, env, "has(TestAllTypes{map_bool_enum: {true: 99}}.map_bool_enum)"),
			compile(t, env, "has(TestAllTypes{standalone_enum: 99}.standalone_enum)")))
		assertInconclusive(t, r, "a divergence", "unknown values for closed protobuf enum fields")
	})
}

func TestVerifyEquivalenceProto2DynamicOrOptionalExtensionVsErrorReturnsViolated(t *testing.T) {
	paramTable(t, "verifyEquivalence_proto2DynamicOrOptionalExtensionVsError_returnsViolated", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := proto2Env(t)
		r := must(t)(g.proto2Verifier(env, checked).VerifyEquivalence(compile(t, env, a["exprA"]), compile(t, env, a["exprB"])))
		assertExact(t, r, verifier.Violated)
	})
}

func TestVerifyEquivalenceProto2UnknownClosedEnumSameExprReturnsVerified(t *testing.T) {
	single(t, "verifyEquivalence_proto2UnknownClosedEnumSameExpr_returnsVerified", func(t *testing.T, g *goldenRun) {
		env := proto2Env(t)
		ast := compile(t, env, "TestAllTypes{standalone_enum: 99}")
		assertExact(t, must(t)(g.proto2Verifier(env, checked).VerifyEquivalence(ast, ast)), verifier.Verified)
	})
}

// zeroEnv is ZERO_CEL (bound) or UNBOUND_ZERO_CEL: CEL with `zero(int) -> int`.
func zeroEnv(t testing.TB, bound bool, opts ...cel.EnvOption) *cel.Env {
	ov := []cel.OverloadOpt{}
	if bound {
		ov = append(ov, cel.UnaryBinding(func(ref.Val) ref.Val { return types.Int(0) }))
	}
	return extendEnv(t, javaTestEnv(t), append([]cel.EnvOption{
		cel.Function("zero", cel.Overload("zero_int", []*cel.Type{cel.IntType}, cel.IntType, ov...))}, opts...)...)
}

func zeroAxiom(env *cel.Env, value int64) *verifier.FunctionAxiom {
	return verifier.NewFunctionAxiom(verifier.FunctionDeclFromCEL(env.Functions()["zero"])).
		Unary("zero_int", func(c *smt.Context, ts *verifier.TypeSystem, sink func(*smt.Term), arg *smt.Term) (*smt.Term, bool) {
			return ts.MkInt(value), true
		}, false)
}

type verifierCall func(t *testing.T, env *cel.Env, v *verifier.Verifier) verifier.Result

func alwaysTrue(e string) verifierCall {
	return func(t *testing.T, env *cel.Env, v *verifier.Verifier) verifier.Result {
		return must(t)(v.IsAlwaysTrue(compile(t, env, e)))
	}
}

func satisfiable(e string) verifierCall {
	return func(t *testing.T, env *cel.Env, v *verifier.Verifier) verifier.Result {
		return must(t)(v.IsSatisfiable(compile(t, env, e)))
	}
}

func equivalent(a, b string) verifierCall {
	return func(t *testing.T, env *cel.Env, v *verifier.Verifier) verifier.Result {
		return must(t)(v.VerifyEquivalence(compile(t, env, a), compile(t, env, b)))
	}
}

func (g *goldenRun) zeroVerifier(env *cel.Env, opts ...verifier.Option) *verifier.Verifier {
	return g.verifierWith(env, "ZERO_CEL", nil, opts...)
}

func TestCegarChecksWitnessWithRuntime(t *testing.T) {
	cases := []struct {
		name    string
		call    verifierCall
		status  verifier.Status
		message string
	}{
		{"COUNTEREXAMPLE_CONFIRMED", alwaysTrue("zero(x) == 1"), verifier.Violated, "Condition is not always true. The CEL runtime confirmed a counterexample the verifier approximated. Counterexample input:"},
		{"ERROR_COUNTEREXAMPLE_CONFIRMED", alwaysTrue("zero(x) / zero(x) == 1"), verifier.Violated, "The CEL runtime confirmed a counterexample the verifier approximated."},
		{"DISPATCH_ERROR_COUNTEREXAMPLE_CONFIRMED", alwaysTrue("dyn(zero(x)) + 'a' == 'a'"), verifier.Violated, "The CEL runtime confirmed a counterexample the verifier approximated."},
		{"BAD_FORMAT_COUNTEREXAMPLE_CONFIRMED", alwaysTrue("int('abc') == zero(x)"), verifier.Violated, "The CEL runtime confirmed a counterexample the verifier approximated."},
		{"EXACT_COUNTEREXAMPLE", alwaysTrue("x != 1"), verifier.Violated, "Condition is not always true. Counterexample input:"},
		{"SATISFYING_INPUT_CONFIRMED", satisfiable("zero(x) == 0"), verifier.Verified, "Condition is satisfiable. The CEL runtime confirmed a satisfying input the verifier approximated. Satisfying input:"},
		{"DIVERGENCE_CONFIRMED", equivalent("zero(x)", "1"), verifier.Violated, "Equivalence violation detected. The CEL runtime confirmed a divergence the verifier approximated. Counterexample input:"},
		{"NUMERICALLY_EQUAL_KEYS", satisfiable("zero(x) == 0 && 0 in dyn_int_map && 0u in dyn_int_map && dyn_int_map[0] != dyn_int_map[0u]"), verifier.Inconclusive, "Potential satisfying input:"},
		{"BYTES_KEY", satisfiable("zero(x) == 0 && b'a' in dyn_int_map"), verifier.Inconclusive, "Potential satisfying input:"},
		{"NEGATIVE_KEY", satisfiable("zero(x) == 0 && -1 in dyn_int_map"), verifier.Verified, "The CEL runtime confirmed a satisfying input the verifier approximated."},
		{"INEXACT_WITNESS", alwaysTrue("zero(test_all_types.single_int64) == 1"), verifier.Inconclusive, "Potential counterexample input:"},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			g := newGoldenRun(t, z3+"cegar_checksWitnessWithRuntime["+c.name+"]")
			env := zeroEnv(t, true)
			r := c.call(t, env, g.zeroVerifier(env, checked))
			expectStatus(t, r, c.status)
			expectContains(t, r.Message(), c.message)
			g.check()
		})
	}
}

func TestCegarRuntimeRefutesWitnessOmitsIt(t *testing.T) {
	cases := []struct {
		name string
		call verifierCall
	}{
		{"COUNTEREXAMPLE", alwaysTrue("zero(x) == 0")},
		{"SATISFYING_INPUT", satisfiable("zero(x) == 1")},
		{"DIVERGENCE", equivalent("zero(x)", "0")},
		{"ERROR_DIVERGENCE", equivalent("zero(x) / zero(x)", "1 / zero(x)")},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			g := newGoldenRun(t, z3+"cegar_runtimeRefutesWitness_omitsIt["+c.name+"]")
			env := zeroEnv(t, true)
			r := c.call(t, env, g.zeroVerifier(env, checked))
			expectStatus(t, r, verifier.Inconclusive)
			if !strings.HasSuffix(r.Message(), "doesn't model exactly: calls to `zero`.") {
				if msg := "message " + r.Message() + " doesn't end with the approximation sources"; !diverges(t, msg) {
					t.Error(msg)
				}
			}
			if r.Witness != nil {
				t.Errorf("witness = %v, want none", r.Witness)
			}
			g.check()
		})
	}
}

func TestCegarNotAttemptedStaysInconclusive(t *testing.T) {
	for _, name := range []string{"OFF", "UNKNOWN_IDENTIFIERS"} {
		name := name
		t.Run(name, func(t *testing.T) {
			g := newGoldenRun(t, z3+"cegar_notAttempted_staysInconclusive["+name+"]")
			env := zeroEnv(t, true)
			v := g.zeroVerifier(env, unchecked)
			if name == "UNKNOWN_IDENTIFIERS" {
				v = g.zeroVerifier(env, checked, verifier.UnknownIdentifiers("unknown_var"))
			}
			r := must(t)(v.IsAlwaysTrue(compile(t, env, "zero(x) == 1")))
			expectStatus(t, r, verifier.Inconclusive)
			expectNotContains(t, r.Message(), "CEL runtime")
			g.check()
		})
	}
}

func TestCegarCantEvaluateSaysWhy(t *testing.T) {
	maybe := func(result ref.Val) cel.EnvOption {
		return cel.Function("maybe", cel.Overload("maybe_int", []*cel.Type{cel.IntType}, cel.BoolType,
			cel.UnaryBinding(func(ref.Val) ref.Val { return result })))
	}
	cases := []struct {
		name, java, expr, reason string
		env                      func(t *testing.T) *cel.Env
	}{
		{"UNBOUND_FUNCTION", "UNBOUND_ZERO_CEL", "zero(x) == 1", "No matching overload for function 'zero'",
			func(t *testing.T) *cel.Env { return zeroEnv(t, false) }},
		// cel-go has no late-bound functions: the function is unbound.
		{"LATE_BOUND_FUNCTION", "UNBOUND_ZERO_CEL", "zero(x) == 1", "No matching overload for function 'zero'",
			func(t *testing.T) *cel.Env { return zeroEnv(t, false) }},
		// cel-go has no iteration limit.
		{"ITERATION_LIMIT", "ZERO_CEL", "[1].all(i, zero(i) == 0)", "Iteration budget exceeded",
			func(t *testing.T) *cel.Env { return zeroEnv(t, true) }},
		// cel-go has no async bindings: the function is unbound.
		{"ASYNC_FUNCTION", "UNBOUND_ZERO_CEL", "zero(x) == 1", "evaluated in synchronous mode",
			func(t *testing.T) *cel.Env { return zeroEnv(t, false) }},
		{"NULL_RESULT", "CEL", "maybe(x)", "a function returned null",
			func(t *testing.T) *cel.Env { return extendEnv(t, javaTestEnv(t), maybe(nil)) }},
		{"UNKNOWN_RESULT", "CEL", "maybe(x)", "it evaluated to unknowns",
			func(t *testing.T) *cel.Env { return extendEnv(t, javaTestEnv(t), maybe(types.NewUnknown(1, nil))) }},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			g := newGoldenRun(t, z3+"cegar_cantEvaluate_saysWhy["+c.name+"]")
			env := c.env(t)
			r := must(t)(g.verifierWith(env, c.java, nil, checked).IsAlwaysTrue(compile(t, env, c.expr)))
			expectStatus(t, r, verifier.Inconclusive)
			if !javaContainsMatch(`The CEL runtime couldn't check it: .*\. (Potential counterexample input:|\(The)`, r.Message()) {
				if msg := "message " + r.Message() + " doesn't say why the runtime couldn't check it"; !diverges(t, msg) {
					t.Error(msg)
				}
			}
			expectContains(t, r.Message(), c.reason)
			g.check()
		})
	}
}

func TestCegarExactMatchCantEvaluateSaysWhy(t *testing.T) {
	single(t, "cegar_exactMatchCantEvaluate_saysWhy", func(t *testing.T, g *goldenRun) {
		env := zeroEnv(t, false)
		v := g.verifierWith(env, "UNBOUND_ZERO_CEL", nil, checked, verifier.FunctionAxioms(zeroAxiom(env, 0)))
		r := must(t)(v.IsAlwaysTrue(compile(t, env, "zero(x) == 1")))
		expectStatus(t, r, verifier.Violated)
		if !javaContainsMatch(`Condition is not always true\. The CEL runtime couldn't check it: .*No matching overload for function 'zero'.*\. Counterexample input:`, r.Message()) {
			if msg := "message " + r.Message(); !diverges(t, msg) {
				t.Error(msg)
			}
		}
	})
}

func TestCegarRuntimeDisagreesWithExactMatchInconclusive(t *testing.T) {
	cases := []struct {
		name, message string
		call          verifierCall
	}{
		{"COUNTEREXAMPLE", "a counterexample the verifier found.", alwaysTrue("zero(x) == 0")},
		{"SATISFYING_INPUT", "a satisfying input the verifier found.", satisfiable("zero(x) == 1")},
		{"DIVERGENCE", "a divergence the verifier found.", equivalent("zero(x)", "0")},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			g := newGoldenRun(t, z3+"cegar_runtimeDisagreesWithExactMatch_inconclusive["+c.name+"]")
			env := zeroEnv(t, true)
			r := c.call(t, env, g.zeroVerifier(env, checked, verifier.FunctionAxioms(zeroAxiom(env, 1))))
			expectStatus(t, r, verifier.Inconclusive)
			if want := "Inconclusive: the CEL runtime disagrees with " + c.message; r.Message() != want {
				if msg := "message " + r.Message() + ", want " + want; !diverges(t, msg) {
					t.Error(msg)
				}
			}
			if r.Witness != nil {
				t.Errorf("witness = %v, want none", r.Witness)
			}
			g.check()
		})
	}
}

func TestVerifyEquivalenceMixedApproximateAndExactUnknownOmitsUnknownOriginSource(t *testing.T) {
	paramTable(t, "verifyEquivalence_mixedApproximateAndExactUnknown_omitsUnknownOriginSource", func(t *testing.T, g *goldenRun, a map[string]string) {
		env := zeroEnv(t, true)
		v := g.zeroVerifier(env, unchecked, verifier.UnknownIdentifiers("a"))
		r := must(t)(v.VerifyEquivalence(compile(t, env, a["exprA"]), compile(t, env, a["exprB"])))
		assertInconclusive(t, r, "a divergence", "calls to `zero`")
	})
}

func TestIsAlwaysTrueDynMapEqualToLiteralCanonicalizesAbsentKeys(t *testing.T) {
	single(t, "isAlwaysTrue_dynMapEqualToLiteral_canonicalizesAbsentKeys", func(t *testing.T, g *goldenRun) {
		env := extendEnv(t, javaTestEnv(t), cel.Function("f", cel.Overload("f_dyn", []*cel.Type{cel.DynType}, cel.StringType)))
		ast := compile(t, env, "dyn_var == {'a': 'x'} ? f(dyn_var) == f({'a': 'x'}) : true")
		r := must(t)(g.verifierWith(javaTestEnv(t), "CEL", nil, unchecked).IsAlwaysTrue(ast))
		expectStatus(t, r, verifier.Verified)
	})
}

func TestIsAlwaysTrueJSONFieldNamesPresenceAndOneofReturnsVerified(t *testing.T) {
	single(t, "isAlwaysTrue_jsonFieldNamesPresenceAndOneof_returnsVerified", func(t *testing.T, g *goldenRun) {
		env := newEnv(t, cel.JSONFieldNames(true), cel.Container("cel.expr.conformance.proto3"),
			cel.Types(&proto3pb.TestAllTypes{}, &proto3pb.TestAllTypes_NestedMessage{}),
			cel.Variable("test_all_types", cel.ObjectType("cel.expr.conformance.proto3.TestAllTypes")))
		ast := compile(t, env, "has(TestAllTypes{oneofBool: false}.oneofBool)"+
			" && !has(TestAllTypes{singleBool: false}.singleBool)"+
			" && TestAllTypes{oneofBool: false, oneofMsg: TestAllTypes.NestedMessage{}} == TestAllTypes{oneofMsg: TestAllTypes.NestedMessage{}}"+
			" && !has(TestAllTypes{singleFloat: 1e-100}.singleFloat)"+
			" && TestAllTypes{singleFloat: test_all_types.singleFloat}.singleFloat != 0.1")
		assertExact(t, must(t)(g.verifierWith(env, "CEL", nil, checked).IsAlwaysTrue(ast)), verifier.Verified)
	})
}

func TestIsSatisfiableAnyLiteralJSONTypeURLReturnsVerified(t *testing.T) {
	single(t, "isSatisfiable_anyLiteralJsonTypeUrl_returnsVerified", func(t *testing.T, g *goldenRun) {
		env := extendEnv(t, javaTestEnv(t), cel.JSONFieldNames(true))
		ast := compile(t, env, "google.protobuf.Any{typeUrl: 'type.googleapis.com/google.protobuf.Int64Value'} == 0")
		assertRuntimeConfirmed(t, must(t)(g.verifierWith(env, "CEL", nil, checked).IsSatisfiable(ast)), verifier.Verified)
	})
}

func TestIsSatisfiableJSONFieldNamesAnyTypeURLApproximatesUnpack(t *testing.T) {
	single(t, "isSatisfiable_jsonFieldNamesAnyTypeUrl_approximatesUnpack", func(t *testing.T, g *goldenRun) {
		env := newEnv(t, cel.JSONFieldNames(true))
		ast := compile(t, env, "google.protobuf.Any{typeUrl: 'type.googleapis.com/google.protobuf.Int64Value'} == 0")
		r := must(t)(g.verifierFor(env, unchecked).IsSatisfiable(ast))
		assertInconclusive(t, r, "a satisfying input", "unpacking google.protobuf.Any literals")
	})
}

func TestTranslateFunctionCallStaticallyResolvedSkipsDeadOverloads(t *testing.T) {
	single(t, "translateFunctionCall_staticallyResolved_skipsDeadOverloads", func(t *testing.T, g *goldenRun) {
		env := newEnv(t, cel.Function("spy_func",
			cel.Overload("spy_func_int", []*cel.Type{cel.IntType}, cel.BoolType),
			cel.Overload("spy_func_string", []*cel.Type{cel.StringType}, cel.BoolType)))
		var requested []string
		spy := func(id string) verifier.OverloadTranslator {
			return func(c *smt.Context, ts *verifier.TypeSystem, sink func(*smt.Term), args, approx []*smt.Term) (verifier.OverloadResult, bool) {
				requested = append(requested, id)
				return verifier.OverloadResult{Value: ts.WrapBool(c.MkTrue()), Approx: c.MkFalse()}, true
			}
		}
		axiom := verifier.NewFunctionAxiom(verifier.FunctionDeclFromCEL(env.Functions()["spy_func"])).
			Overload("spy_func_int", spy("spy_func_int")).
			Overload("spy_func_string", spy("spy_func_string"))
		must(t)(g.verifierFor(env, unchecked, verifier.FunctionAxioms(axiom)).IsSatisfiable(compile(t, env, "spy_func(42) == true")))
		if strings.Join(requested, ",") != "spy_func_int" {
			t.Errorf("requested translations %v, want [spy_func_int]", requested)
		}
	})
}
