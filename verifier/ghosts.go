package verifier

import "github.com/swist/cel-go-verifier/smt"

// These are only names for what the proofs in search.cube are about. Nothing calls them.

// ruledOut: no input meets the constraints and all of terms.
func ruledOut(terms []*smt.Term) bool { panic("only for proofs") }

// possible: some input does.
func possible(terms []*smt.Term) bool { panic("only for proofs") }

// confirmed: the CEL runtime ran on w and agrees that it's a match.
func confirmed(w *Witness) bool { panic("only for proofs") }

// question is what s was made to answer.
func question(s smt.Solver) []*smt.Term { panic("only for proofs") }

// biased: s also has preferences, so it says unsat too easily.
func biased(s smt.Solver) bool { panic("only for proofs") }
