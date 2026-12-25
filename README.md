# cel-go-verifier

A Go port of [cel-java's verifier](https://github.com/google/cel-java/tree/main/verifier)
(revision `c39b3f6e32f38c7138300f012e1760d912dd7737`). It proves properties of
[CEL](https://cel.dev) expressions and policies with Z3, and finds counterexamples:

- satisfiability (`IsSatisfiable`) and validity (`IsAlwaysTrue`) of an expression,
- equivalence of two expressions (`VerifyEquivalence`),
- implications under bound symbols (`VerifyImplication`),
- equivalence and invariants of [CEL policies](https://github.com/cel-expr/cel-policy)
  (`policyverifier`),
- a CLI with the same commands as cel-java's tool, except the REPL.

It also adds theories for the Kubernetes CEL libraries (package `kube`).

The port aims to translate exactly like cel-java. For every test in cel-java's
verifier test suite, the Go port sends Z3 the same queries, compared against
transcripts recorded from cel-java.

## Layout

| Path | Contents |
| --- | --- |
| `verifier/` | The verifier: CEL → SMT translation, axioms, BMC unrolling of comprehensions, search, counterexamples, canonicalization |
| `policyverifier/` | Policy equivalence and `verification:` invariants (cel-go's policy compiler) |
| `cmd/cel-verifier/` | CLI: `check-sat`, `check-valid`, `verify-equiv`, `verify-policy` |
| `kube/` | Axioms for `k8s.io/apiserver/pkg/cel/library` |
| `smt/` | Hash-consed SMT terms mirroring the Z3 API, an SMT-LIB printer and parser |
| `smt/z3proc/` | Backend that drives the `z3` executable over SMT-LIB (default) |
| `smt/z3cgo/` | Backend on libz3 through cgo (`-tags z3cgo`) |
| `internal/smtdiff/` | Transcript recorder and canonicalizing comparator |
| `javaref/` | Maven harness that runs cel-java's tests and records their Z3 transcripts |
| `testdata/golden/` | The recorded transcripts (gzipped), axiom declarations and test-case tables |

[`PROOFS.md`](PROOFS.md) says which parts of the Go code are proved, and what they rely on.

## Requirements

- Go 1.27 (required by `k8s.io/apiserver` v0.38).
- Z3 4.14.1 (the version the goldens were recorded with):
  - the default backend runs `z3` from `$Z3_PATH` or `PATH`;
  - the cgo backend needs libz3 and its headers:
    ```bash
    CGO_CFLAGS=-I/opt/z3/include CGO_LDFLAGS=-L/opt/z3/lib LD_LIBRARY_PATH=/opt/z3/lib go test -tags z3cgo ./verifier/
    ```

Tests that need Z3 skip when it isn't found.

## Usage

```go
env, _ := cel.NewEnv(cel.Variable("x", cel.IntType))
v, _ := verifier.New(env, verifier.Timeout(5*time.Second))
a, _ := env.Compile("x > 10")
b, _ := env.Compile("10 < x")
r, _ := v.VerifyEquivalence(a, b)
fmt.Println(r.Status, r.Message()) // VERIFIED
```

Options: `Timeout`, `ComprehensionUnrollLimit` (default 5), `UnknownIdentifiers`,
`Types` (a `TypeProvider` for messages; `NewProtoTypeProvider` covers protos),
`FunctionAxioms` (custom functions), `Backend`, `Recorder`, and hooks for
extension libraries (`MessageFormatters`, `ObjectConstraints`).

A result is `VERIFIED`, `VIOLATED` (with a concrete counterexample in
`Result.Witness`), or `INCONCLUSIVE`. Inconclusive means a counterexample may
exist, but it depends on something the verifier models only approximately,
and the message says what.

### CLI

```bash
go run ./cmd/cel-verifier check-valid --expr "x > 0" --var x:int
```

```bash
go run ./cmd/cel-verifier verify-policy --file policy.yaml --var port:int -fmt json
```

Flags: `--var/-v name:type` (repeatable; `int`, `uint`, `string`, `bool`,
`double`, `bytes`, `dyn`, `timestamp`, `duration`, `list<T>`, `map<K, V>`,
`optional<T>`, and the protobuf well-known types), `--unknown/-u`, `--timeout`
(seconds), `--unroll-limit`, `--output_format/-fmt TEXT|JSON`, `--backend proc|cgo`.
Exit codes: 0 verified, 1 violated, 2 inconclusive, 3 error.

### Kubernetes libraries

```go
env, _ := cel.NewEnv(append(kube.EnvOptions(), cel.Variable("s", cel.StringType))...)
v, _ := verifier.New(env, kube.VerifierOptions()...)
a, _ := env.Compile("!isIP(s) || !cidr('10.1.0.0/16').containsIP(s) || cidr('10.0.0.0/8').containsIP(s)")
r, _ := v.IsAlwaysTrue(a) // VERIFIED
```

| Library | Model |
| --- | --- |
| Quantity | Value in nano units (`quantity('1') == quantity('1000m')`). Order, `sign`, and `add`/`sub` are exact. `isInteger`, `asInteger` and `asApproximateFloat` depend on how a quantity is written (`1000m` isn't an integer), so they're exact for constants only |
| Lists (`isSorted`, `sum`, `min`, `max`, `indexOf`, `lastIndexOf`) | Exact up to 5 elements, the unroll limit. Longer lists, NaNs and mixed numeric kinds leave the result unconstrained (approximate) |
| IP / CIDR | Family and address as an integer (plus the prefix length). Equality, family, address classes (`isLoopback`, `isGlobalUnicast`, ...), `containsIP`/`containsCIDR`, `masked`, `prefixLength` and `ip` are exact |
| Semver | Major/minor/patch and pre-release. Equality and order are exact, except the order of two different pre-releases of the same version |
| Format | `format.<name>()` and `format.named` are exact; `validate` is uninterpreted |
| Authorizer | Uninterpreted: the same check has the same outcome, and nothing else is assumed |

Conversions from constant strings (`quantity('1Gi')`, `cidr('10.0.0.0/8')`, ...)
are evaluated by the Kubernetes libraries themselves. Conversions from other
strings are uninterpreted but consistent: `isIP(s)` holds exactly when `ip(s)`
doesn't fail. Counterexamples that depend on them are inconclusive.

Variables of the libraries' types (e.g. `net.IP`) get valid representations,
and their counterexamples display as `ip('10.0.40.210')`. The tests replay
such counterexamples through the Kubernetes runtime.

## Correspondence with cel-java

`javaref/` builds cel-java's verifier sources against the published `dev.cel`
jars. A test listener writes every Z3 interaction to
`testdata/golden/java/<TestClass>.<test>.smt2.gz`. The Go tests record their own
interactions in the same format. `internal/smtdiff` canonicalizes both
transcripts and compares them query by query, assertion by assertion. Before
comparing, it expands `let`s, flattens associative operators as Z3's printer
does, and normalizes literals and string aliases.

| Test class | Transcripts | Match |
| --- | --- | --- |
| `CelVerifierZ3ImplTest` | 1883 compared | cgo backend: 1804 identical, 67 model-dependent, 12 known divergences. Process backend: 1787, 77, 18 |
| `CelVerifierToolTest`, `FormatUtilsTest` | 29 + 5 | all that the Go tests produce |
| `CelPolicyVerifierImplTest` | 33 compared | 19 (outcomes all match) |
| `CanonicalizationOptimizerTest` | 184 cases | all (no solver; trees compared) |

A transcript that matches up to Z3's first satisfiable check and differs only
after it counts as model-dependent. Z3 picks models by internal term ids, and the
JVM's garbage collector recycles those ids unpredictably. The tests still check
the verdict and message of such cases.

Divergences, each listed with its reason in `verifier/javacompat_test.go`
(transcripts) or `verifier/divergences_test.go` (verdicts). A divergence that
no longer diverges fails the run:

- **cel-go's environment differs from cel-java's.** cel-go's stdlib has
  `int(duration)`, and its lists extension declares `sort` per element type.
  Its checker types the well-known type literals (`google.protobuf.Struct`, ...)
  as the CEL types they unwrap to. It has no identifiers for enum types, and it
  doesn't apply JSON field names to `google.protobuf.Any`. It also types
  `dyn_var.value()` and the `optional_type` identifier differently.
- **The runtime oracle.** With CEGAR on, the verifier checks witnesses with
  cel-go's runtime, which differs from cel-java's in places. It rejects
  mistyped protobuf container entries, and it can't build Any literals whose
  payload doesn't unpack. It saturates out-of-range durations unpacked from an
  Any, reads `google.protobuf.Empty` in an Any as a message, and doesn't
  range-check Duration literals. It also has no iteration limit and no async
  bindings. Where the oracle disagrees, the verdict is a sound `INCONCLUSIVE`.
- **The z3 process backend.** Z3's simplifier orders arguments by term
  creation, and only the cgo backend creates terms in cel-java's order
  (7 transcripts). On one query parsed from text, z3 runs out of memory, so
  that test doesn't run with the process backend.
- **cel-java's own failures.** Some upstream tests fail in the Java harness too,
  because the published 0.15.0 runtime predates the verifier. Their transcripts
  are unaffected.
- **Policy composition.** cel-go's policy compiler composes rules with
  `cel.@block`, which yields different (equivalent) expressions for policies
  with several matches. Set `STRICT_POLICY_GOLDEN=1` to compare these
  transcripts anyway.
- **Canonicalization text.** For rewritten `exists`/`all` macros, cel-java's
  expected text is the unparse of a stale macro call and shows only the
  predicate. The test compares the comprehension's predicate instead.

A full run of the verifier tests lists the goldens no test compared. Those left
are tests of features the Go side lacks (cel-java's CSE optimizer, protobuf type
masks), timeouts, and cases cel-go's checker rejects.

### Regenerating the goldens

```bash
javaref/scripts/sync.sh <cel-java checkout> <cel-conformance checkout> <cel-policy checkout>
```

```bash
cd javaref && mvn -q test
```

`sync.sh` copies the verifier sources, tests and their inputs, drops the REPL,
and patches in the dump hooks (`scripts/patch.py`). It also fetches `protoc`.
The checkouts are github.com/google/cel-java, github.com/cel-expr/cel-conformance
and github.com/cel-expr/cel-policy.
The listener writes the transcripts to `testdata/golden/java`; gzip them. Then
record the cel-java revision in `javaref/SOURCE_REVISION`.

The Go mirrors of parameterized tests read their parameters, and the golden
name of each, from `testdata/golden/params.json`. TestParameterInjector
truncates and numbers long test names, so the names come from an index the
dump writes:

```bash
cd javaref && mvn test -Dtest=CelVerifierZ3ImplTest -Dsmtdump.index=/tmp/index.tsv
```

```bash
python3 javaref/scripts/params.py <cel-java checkout>/verifier/src/test/java/dev/cel/verifier/CelVerifierZ3ImplTest.java /tmp/index.tsv > testdata/golden/params.json
```

To compare how Z3 sees the two sides, log the Z3 API calls of a Java test with
`-Dz3log.test=<test name> -Dz3log.file=<file>`. For the Go side, set `Z3_LOG=<file>`
with the cgo backend.

### Running the comparison

```bash
Z3_PATH=/opt/z3/bin/z3 go test ./...
```

```bash
go test ./verifier/ -dump_transcripts=/tmp/out
```

`-dump_transcripts` writes each Go transcript, and for mismatches pretty renders
of the Java and Go queries (`.want.txt`, `.got.txt`). `-strict_golden=false` reports mismatches without failing.
