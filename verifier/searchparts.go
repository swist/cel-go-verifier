package verifier

import "github.com/swist/cel-go-verifier/smt"

// The steps of a search that search.cube uses but doesn't look into.

func (q *query) context() *smt.Context { return q.c }

func (q *query) unmodeled() *smt.Term { return q.tr.x.hasUnmodeledResult() }

func (q *query) search(cond, taint, unknownCond *smt.Term, isCounterexample bool, candidate, exactMessage string, check runtimeChecker) (Result, error) {
	ls := &learnedState{base: q.tr.typeConstraints()}
	defer ls.close()
	return q.searchWith(ls, cond, taint, unknownCond, isCounterexample, candidate, exactMessage, check)
}

func (check runtimeChecker) run(w *Witness, countInternalErrors bool) runtimeCheck {
	if check == nil {
		check = uncheckedRuntime
	}
	return check(w, countInternalErrors)
}

// refine defines the doubles, floats and map values that m gets wrong, for s and all later
// solvers of the search. It reports whether there were any.
func (q *query) refine(m smt.Model, s smt.Solver, ls *learnedState) (bool, error) {
	defs, err := q.tr.ts.defineDoublesContradictedBy(m)
	if err != nil {
		return false, err
	}
	mapDefs, err := q.tr.ts.defineMapValuesContradictedBy(m, q.v.limit)
	if err != nil {
		return false, err
	}
	defs = append(defs, mapDefs...)
	if len(defs) == 0 {
		return false, nil
	}
	ls.learned = append(ls.learned, defs...)
	s.Assert(defs...)
	return true, nil
}

func (q *query) preferKnownNames(m smt.Model) ([]*smt.Term, error) {
	return q.tr.ts.preferKnownTypeNamesOver(m)
}

// unsettled is how many definitions and preferences are left to add, at most. A float can
// get two definitions: for one value, and then for all.
func (q *query) unsettled() int {
	ts := q.tr.ts
	n := len(ts.undefinedDoubles) + len(ts.uncanonicalizedMapValues.keys) + len(ts.unrestrictedTypeValues.keys)
	for _, d := range ts.undefinedFloats.keys {
		if !ts.pointRefinedFloats[d] {
			n++
		}
		if !ts.narrowedFloats[d] {
			n++
		}
	}
	return n
}

func newError(msg string) error { return &Error{msg} }
