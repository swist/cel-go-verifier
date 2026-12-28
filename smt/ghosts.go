package smt

// These are only names for what the proofs in intern.cube are about. Nothing calls them.

// taken is how many keys in byKey are key, or key and one or more pluses.
func taken[T any](byKey map[string]*T, key string) int { panic("only for proofs") }

// fewerLeft is always true. It says that if key is in byKey, then key+"+" has fewer taken.
func fewerLeft[T any](byKey map[string]*T, key string) bool { panic("only for proofs") }
