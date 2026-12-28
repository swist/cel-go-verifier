# Proofs

This verifier is only worth something if VERIFIED is never said lightly. [gocube](https://github.com/swist/gocube), a Go superset with proofs that are erased before the Go compiler runs, checks four places that this rests on. The `.cube` files are the source, and the `.go` files next to them are generated.

```sh
go install github.com/swist/gocube@main
gocube build ./...     # a few seconds
gocube verify ./...    # also fails if a generated file is out of date
```

## What is proved

| File | For all inputs |
|---|---|
| `verifier/search.cube` | VERIFIED, for validity, equivalence and implication, means that Z3 ruled out a counterexample, and also an unmodelled result that could stand in for one |
| | VIOLATED means that Z3 found an exact counterexample, or that the CEL runtime confirmed an approximate one, and there is a witness |
| | For satisfiability it's the other way around |
| | An "unsat" that Z3 only gave because of preferred type names is never used. It asks again without them |
| | It asks Z3 again only finitely often |
| `smt/intern.cube` | A context gives out a term, declaration or sort that consists of exactly what was asked for, whatever its names look like |
| | It never loses or replaces one that it gave out before |
| | The search for a free key ends |
| `cmd/cel-verifier/exitcode.cube` | Exit code 0 means that every invariant is VERIFIED |
| `policyverifier/invariant.cube` | An invariant from a policy file has an id and an assert |

## What is not

- **That the translation from CEL to SMT is right.** That is most of the code. The transcripts compared with cel-java cover it.
- **That Z3 is right**, and that the axioms and learned definitions are.
- **Everything in the `trusted` lines**: `verifier/trusted.cube` and the top of the other files. `verifier/ghosts.go` has names for ideas, such as "no input meets these terms". `smt/ghosts.go` has names for why the search for a free key ends. Nothing calls them.
- **That nobody changes a term** after it's made. The `parts` methods in `smt/tables.go` have to list every field that matters, too.
- **That a datatype is always declared the same way.** A second one with the same name gets the constructors of the first.
- **That names which are different here are also different for Z3**, in the text that `smt/print.go` writes.

## What changed in the code

- **Terms are compared before they're shared.** Before, two terms with the same key were taken for the same one, and a key is made of names that can hold any character. `x` of a sort called `a()Int` was the same constant as `x()U:a` of sort `Int`. The keys are as they were.
- **A `|` in an overload id is escaped.** Before, a call that could mean the overloads `a` or `b` was taken for a call to an overload `a|b`.
- `verifier/search.cube` has `search` and `checkSat` as they were. Steps that the checker doesn't look into are now methods in `searchparts.go`, and assertions are passed as a slice.
- **An unknown solver status is an error.** Before, any status other than `Sat` and `Unknown` counted as unsat, and so as VERIFIED. Both backends here only return the three known ones, but `smt.Backend` is an interface that anyone can implement.
- **A search that gets nowhere is an error.** Each time Z3's model is wrong about a double, a float or a map, `checkSat` adds a definition and asks again. It only ended because a model never contradicts a definition that it was given. Now it counts what is left to define, and stops if that doesn't go down.
- `policyExitCode` treats an unknown status as inconclusive. Before, it gave 0.

## Changing it

Edit the `.cube` file and run `gocube build ./...`. For example, if `checkSat` keeps an unsat that it got with preferences:

```
verifier/search.cube:155:13: can't prove that a round of the loop keeps this invariant
```
