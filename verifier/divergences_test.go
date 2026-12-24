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
	"TestIsSatisfiableAnyLiteralJSONTypeURLReturnsVerified":                                                                                                                            celGoChecker + "doesn't apply JSON field names to google.protobuf.Any",
	"TestIsSatisfiableJSONFieldNamesAnyTypeURLApproximatesUnpack":                                                                                                                      celGoChecker + "doesn't apply JSON field names to google.protobuf.Any",
	"TestCegarCantEvaluateSaysWhy/NULL_RESULT":                                                                                                                                         celGoRuntime + "reads a binding's nil result as an error",
	"TestCegarCantEvaluateSaysWhy/ITERATION_LIMIT":                                                                                                                                     celGoRuntime + "has no comprehension iteration limit",
	"TestCegarCantEvaluateSaysWhy/ASYNC_FUNCTION":                                                                                                                                      celGoRuntime + "has no async bindings, so the function is unbound",
	"TestIsAlwaysTrueEmptyTypeProviderExcludesUnwrappedWktAndAstEnumReturnsVerified/type_dyn_var___=_GlobalEnum":                                                                       celGoChecker + "has no identifiers for enum types",
	"TestIsAlwaysTrueEmptyTypeProviderExcludesUnwrappedWktAndAstEnumReturnsVerified/type_dyn_var___=_TestAllTypes.NestedEnum":                                                          celGoChecker + "has no identifiers for enum types",
	"TestIsAlwaysTrueEmptyTypeProviderExcludesUnwrappedWktAndAstEnumReturnsVerified/type_dyn_var___=_google.protobuf.Int64Value":                                                       celGoChecker + "types well-known type literals as the CEL types they unwrap to",
	"TestIsAlwaysTrueEmptyTypeProviderExcludesUnwrappedWktAndAstEnumReturnsVerified/type_dyn_var___=_google.protobuf.ListValue":                                                        celGoChecker + "types well-known type literals as the CEL types they unwrap to",
	"TestIsAlwaysTrueEmptyTypeProviderExcludesUnwrappedWktAndAstEnumReturnsVerified/type_dyn_var___=_google.protobuf.NullValue":                                                        celGoChecker + "types well-known type literals as the CEL types they unwrap to",
	"TestIsAlwaysTrueEmptyTypeProviderExcludesUnwrappedWktAndAstEnumReturnsVerified/type_dyn_var___=_google.protobuf.Struct":                                                           celGoChecker + "types well-known type literals as the CEL types they unwrap to",
	"TestIsAlwaysTrueEmptyTypeProviderExcludesUnwrappedWktAndAstEnumReturnsVerified/type_dyn_var___=_google.protobuf.Value":                                                            celGoChecker + "types well-known type literals as the CEL types they unwrap to",
	"TestIsSatisfiableUnverifiedTailPastUnrollLimitReturnsInconclusive/1.cel.bind_m,___a____x_,__b____x_,__c____x_,__d____x_,__e____x_,__f___dyn__c58130de":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedTailPastUnrollLimitReturnsInconclusive/2.dyn_TestAllTypes_map_string_string__dyn___a____x_,__b____x_,__c____x_,___f466f894":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerMultipleSourcesConfirmed/1._expr___type_TestAllTypes_map_string_string___dyn_1____a___.map_strin_a592be33":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerMultipleSourcesConfirmed/2._expr___type_[TestAllTypes_map_string_string____a___dyn_1___.map_stri_fdacafab":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerMultipleSourcesConfirmed/3._expr___cel.bind_v,_TestAllTypes_map_string_int64____a___dyn_[0.0___0_e571d6b2":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerMultipleSourcesConfirmed/4._expr___TestAllTypes_map_string_string____a___dyn_[1]___.map_string_s_6afb2f6a":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerMultipleSourcesConfirmed/5._expr___TestAllTypes_map_string_string____a___dyn_1.0___.map_string_s_861688dd":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerMultipleSourcesConfirmed/6._expr___dyn_[1]__in_[TestAllTypes_map_string_string____a___dyn_[1.0]__cb5c77e":                             celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerMultipleSourcesConfirmed/7._expr___optional.of_TestAllTypes_map_string_string____a___dyn_[1.0]___5ef00394":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerMultipleSourcesConfirmed/8._expr___TestAllTypes_map_string_string____a___dyn_[1.0]___.map_string_50bba1ff":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerMultipleSourcesConfirmed/9._expr_____a___TestAllTypes_map_string_string____a___dyn_[1.0]___.map__ad3f6fef":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/1.dyn_TestAllTypes_map_string_string____a___dyn_1___.map_string_string__==___a___1_":                               celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/10.[TestAllTypes_map_string_int64____a___dyn__str____.map_string_int64].exists_m,_dyn_m__==___a____str___":         celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/11.[TestAllTypes_map_string_string____a___dyn_1___].exists_t,_dyn_t._map_string_string.orValue______==___a___1__":  celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/12.[TestAllTypes_map_string_string____a___dyn_1___].exists_i,_t,_i_==_0____dyn_t.map_string_string__==___a___1__":  celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/13.__k___TestAllTypes_map_string_string____a___dyn_1____.exists_k,_v,_dyn_v.map_string_string__==___a___1__":       celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/14.[TestAllTypes_map_string_string____a___dyn_1___].map_t,_t_.exists_u,_dyn_u.map_string_string__==___a___1__":     celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/15._b_____k___TestAllTypes_map_string_string____a___dyn_1_________k___TestAll_86be1489":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/16.[TestAllTypes_map_string_string____a___dyn_1___].map_t,_t_.map_u,_dyn_u.map_string_string__[0]_==___a___1_":     celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/17.dyn_[_optional.of_TestAllTypes_map_string_string____a___dyn_1____][0].map_string_string__==___a___1_":           celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/18.dyn____k___optional.of_TestAllTypes_map_string_string____a___dyn_1_____[_k_].map_string_string__==___a___1_":    celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/19.dyn__[TestAllTypes_map_string_string____a___dyn_1___]___[]_[0].map_string_string__==___a___1_":                  celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/2.dyn_var_==_1____size_TestAllTypes_map_string_string____a___dyn_var__.map_string_string__==_1":                    celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/20.dyn_optional.of_TestAllTypes_map_string_string____a___dyn_1____.value__.map_string_string__==___a___1_":         celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/21.dyn_optional.none__.or_optional.of_TestAllTypes_map_string_string____a___d_cb7c47bf":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/22.dyn_optional.of_TestAllTypes_map_string_string____a___dyn_1____.orValue_Te_4efead96":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/23.dyn__b___[TestAllTypes_map_string_string____a___dyn_1___]___[]_.map_t,_t_[0].map_string_string__==___a___1_":    celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/24.dyn_TestAllTypes__map_string_string__optional.of___a___dyn_1____.map_string_string__==___a___1_":                celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/25.dyn_dyn_TestAllTypes_map_string_string____a___dyn_1____.map_string_string_[_a_]_==_1":                           celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/26.type_TestAllTypes_map_string_string___dyn_1____a___.map_string_string.map_k,_k_[0]__==_int":                     celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/27.TestAllTypes_map_string_string___dyn_1____a___.map_string_string.exists_k,_type_[k][0]__==_int_":                celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/28.type_TestAllTypes_map_string_string___dyn_1____a___.map_string_string.transformList_k,_v,_k_[0]__==_int":        celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/29.cel.bind_m,_TestAllTypes_map_string_string___dyn_1____a___.map_string_string,_type_m.map_k,_k_[0]__==_int_":     celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/3.dyn_TestAllTypes_map_string_string____a___dyn_1____.map_string_string_==___a___1_":                               celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/30.TestAllTypes_map_string_string___dyn_1____a___.map_string_string.exists_k,_v,_type___x___k_[_x_]__==_int_":      celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/31._dyn_TestAllTypes_map_string_string____a___dyn_1___.map_string_string[_a_]___0_.exists_k,_type_[k][0]__==_int_": celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/32.size_TestAllTypes_map_string_string____a___dyn_[1,_2]___.map_string_string[_a_]__==_2":                          celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/33.size_[TestAllTypes_map_string_string____a___dyn_1___.map_string_string[_a_]]__==_1":                             celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/34.TestAllTypes_map_string_string____a___dyn_1___.map_string_string[_a_]___Te_edf2431c":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/35.int_TestAllTypes_map_string_string____a___dyn_42___.map_string_string[_a_]__==_42":                              celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/36.cel.bind_v,_TestAllTypes_map_string_string____a___dyn_1___.map_string_string[_a_],_dyn_v___v__==_2_":            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/37.cel.bind_v,_TestAllTypes_map_string_string____a___dyn_1___.map_string_string[_a_],_v_==_v_":                     celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/38.TestAllTypes_map_string_string____a___dyn_1.0___.map_string_string_==___a___dyn_1__":                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/4.dyn_TestAllTypes_map_string_string____a___dyn_1___.map_string_string[_a_]__==_1":                                 celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/5.dyn__x___in_TestAllTypes_map_int64_int64___dyn__x____2__.map_int64_int64":                                        celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/6.[TestAllTypes_map_string_string____a___dyn_1___].exists_t,_dyn_t.map_string_string__==___a___1__":                celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/7.[TestAllTypes_map_string_string____a___dyn_1___.map_string_string].exists_m,_dyn_m[_a_]__==_1_":                  celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/8.[TestAllTypes_map_string_string____a___dyn_1___].all_t,_dyn_t.map_string_string[_a_]__==_1_":                     celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableUnverifiedProtobufContainerValueReadConfirmed/9.[TestAllTypes_map_string_string____a___dyn_1___].map_t,_dyn_t.map_string_string__[0]_==___a___1_":                celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsSatisfiableRuntimeConfirmed/10.dyn_TestAllTypes_single_any__google.protobuf.Any_type_url___type.googleapis.com_google.protobuf.Duration_50b326fb":                           celGoRuntime + "saturates out-of-range durations and timestamps unpacked from an Any",
	"TestIsSatisfiableRuntimeConfirmed/11.[google.protobuf.Any_type_url___type.googleapis.com_google.protobuf.Duration_,_value__b__x08_x80_x80_x80_419d08ff":                           celGoRuntime + "saturates out-of-range durations and timestamps unpacked from an Any",
	"TestIsSatisfiableRuntimeConfirmed/12.__a___google.protobuf.Any_type_url___type.googleapis.com_google.protobuf.Duration_,_value__b__x08_x80_x8_305128b2":                           celGoRuntime + "saturates out-of-range durations and timestamps unpacked from an Any",
	"TestIsSatisfiableRuntimeConfirmed/13.TestAllTypes_single_duration__google.protobuf.Any_type_url___type.googleapis.com_google.protobuf.Duratio_18622292":                           celGoRuntime + "saturates out-of-range durations and timestamps unpacked from an Any",
	"TestIsSatisfiableRuntimeConfirmed/15.[duration_google.protobuf.Any_type_url___type.googleapis.com_google.protobuf.Duration_,_value__b__x08_x8_8e90d9d5":                           celGoRuntime + "saturates out-of-range durations and timestamps unpacked from an Any",
	"TestIsSatisfiableRuntimeConfirmed/17._google.protobuf.Any_type_url___type.googleapis.com_google.protobuf.Timestamp_,_value__b__x08_x80_x80_x8_e92942d0":                           celGoRuntime + "saturates out-of-range durations and timestamps unpacked from an Any",
	"TestIsSatisfiableRuntimeConfirmed/9.TestAllTypes_single_any__google.protobuf.Any_type_url___type.googleapis.com_google.protobuf.Duration_,_va_557ce101":                           celGoRuntime + "saturates out-of-range durations and timestamps unpacked from an Any",
	"TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive/has_TestAllTypes_map_bool_bool___dyn__x____true__.map_bool_bool_":                                             celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive/has_TestAllTypes_map_bool_bool___true__dyn__x____.map_bool_bool_":                                             celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive/has_TestAllTypes_map_int64_int64___1__dyn__x____.map_int64_int64_":                                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive/has_TestAllTypes_map_int64_int64___dyn__a____2__.map_int64_int64_":                                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive/has_TestAllTypes_map_string_any___dyn_1___null__.map_string_any_":                                             celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive/has_TestAllTypes_map_string_double____a___dyn__x____.map_string_double_":                                      celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive/has_TestAllTypes_map_string_int64____a___dyn_TestAllTypes_____.map_string_int64_":                             celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive/has_TestAllTypes_map_string_string____a___dyn_1___.map_string_string_":                                        celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive/has_TestAllTypes_map_string_string____a___dyn_TestAllTypes_____.map_string_string_":                           celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive/has_TestAllTypes_map_string_string___dyn_1____a___.map_string_string_":                                        celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsAlwaysTrueUnverifiedProtobufContainerEntryReturnsInconclusive/has_TestAllTypes_map_string_value___dyn_1___2__.map_string_value_":                                            celGoRuntime + "rejects mistyped protobuf container entries cel-java's accepts",
	"TestIsAlwaysTrueLinkageDependentContainerEntryReturnsInconclusive/dyn_TestAllTypes_repeated_nested_message__[dyn_TestAllTypes___]_.repeated_nested_message[0]__==_TestAllTypes__": celGoRuntime + "evaluates a mistyped message entry to an error, which cel-java's runtime can't evaluate",
	"TestIsAlwaysTrueLinkageDependentContainerEntryReturnsInconclusive/has_TestAllTypes_map_bool_message___true__dyn_TestAllTypes_____.map_bool_message_":                              celGoRuntime + "evaluates a mistyped message entry to an error, which cel-java's runtime can't evaluate",
	"TestIsAlwaysTrueLinkageDependentContainerEntryReturnsInconclusive/has_TestAllTypes_repeated_nested_message__[dyn_TestAllTypes___]_.repeated_nested_message_":                      celGoRuntime + "evaluates a mistyped message entry to an error, which cel-java's runtime can't evaluate",
	"TestIsAlwaysTrueAnyLiteralReturnsInconclusive/TestAllTypes_single_value__google.protobuf.Any_type_url___type.googleapis.com_cel.expr.conform_e4568837":                            celGoRuntime + "fails to build or reads differently Any literals whose payload doesn't unpack",
	"TestIsAlwaysTrueAnyLiteralReturnsInconclusive/by_==_b______google.protobuf.Any_type_url___type.googleapis.com_google.protobuf.Int64Value_,_value__by__==_0":                       celGoRuntime + "fails to build or reads differently Any literals whose payload doesn't unpack",
	"TestIsAlwaysTrueAnyLiteralReturnsInconclusive/google.protobuf.Any_type_url___type.googleapis.com_does.not.Exist____=_optional.of_1_":                                              celGoRuntime + "fails to build or reads differently Any literals whose payload doesn't unpack",
	"TestIsAlwaysTrueAnyLiteralReturnsInconclusive/google.protobuf.Any_type_url___type.googleapis.com_google.protobuf.Int64Value_,_value__b__x08___==_0":                               celGoRuntime + "fails to build or reads differently Any literals whose payload doesn't unpack",
	"TestIsAlwaysTrueJSONConversionInProtoFieldsRuntimeConfirmedViolated/10.TestAllTypes_single_any__dyn_google.protobuf.Empty____.single_any__=___":                                   celGoRuntime + "reads google.protobuf.Empty in an Any as a message, cel-java's as {}",
	"TestIsAlwaysTrueJSONConversionInProtoFieldsRuntimeConfirmedViolated/11.TestAllTypes__single_any__optional.of_google.protobuf.Empty____.single_any__=___":                          celGoRuntime + "reads google.protobuf.Empty in an Any as a message, cel-java's as {}",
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
// procBehaviorDivergences diverge only with the z3 process backend.
var procBehaviorDivergences = map[string]string{
	// The cgo backend's query (built through the API, in cel-java's term
	// order) is fast; parsed from text, z3 4.14.1 exhausts memory on it.
	"TestIsAlwaysTrueNumericWidthFloatAndOpenEnumIsExact/28._expr___TestAllTypes_map_int32_int64___2147483647__5000000000__.map_int32_int64[21474_5105b553": "z3 runs out of memory on the query parsed from text",
}

func behaviorDivergence(name string) (string, bool) {
	if reason, ok := behaviorDivergences[name]; ok {
		return reason, true
	}
	if !cgoBackend {
		reason, ok := procBehaviorDivergences[name]
		return reason, ok
	}
	return "", false
}

func diverges(t testing.TB, failure string) bool {
	t.Helper()
	reason, ok := behaviorDivergence(t.Name())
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
	names := map[string]string{}
	for name, reason := range behaviorDivergences {
		names[name] = reason
	}
	if !cgoBackend {
		for name, reason := range procBehaviorDivergences {
			names[name] = reason
		}
	}
	for name, reason := range names {
		if divergenceState.ran[name] && !divergenceState.seen[name] && !strings.HasPrefix(reason, intermittent) {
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
