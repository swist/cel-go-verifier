package smt

// termHead is what a term consists of, except for its lists.
type termHead struct {
	Op   Op
	Decl *FuncDecl
	Sort *Sort
	Int  string
	Bits uint64
	RM   RoundingMode
	Name string
}

// parts returns everything that tells t apart from another term. Terms never
// change once they're made, so neither does this.
func (t *Term) parts() termParts {
	h := termHead{Op: t.Op, Decl: t.Decl, Sort: t.Sort, Bits: t.Bits, RM: t.RM, Name: t.Name}
	if t.Int != nil {
		h.Int = t.Int.String()
	}
	return termParts{head: h, args: t.Args, vars: t.Vars, idx: t.Idx, runes: t.Runes}
}

type declHead struct {
	Kind  DeclKind
	Name  string
	Range *Sort
	Cons  *Constructor
	Field int
}

func (d *FuncDecl) parts() declParts {
	return declParts{head: declHead{d.Kind, d.Name, d.Range, d.Cons, d.Field}, domain: d.Domain}
}

type sortHead struct {
	Kind               SortKind
	Name               string
	EBits, SBits, Size int
}

// parts leaves out the constructors of a datatype: its name stands for it.
func (s *Sort) parts() sortParts {
	return sortParts{head: sortHead{s.Kind, s.Name, s.EBits, s.SBits, s.Size}, params: s.Params}
}

func (h termHead) is(other termHead) bool { return h == other }
func (h declHead) is(other declHead) bool { return h == other }
func (h sortHead) is(other sortHead) bool { return h == other }
