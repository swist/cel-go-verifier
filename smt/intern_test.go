package smt

import (
	"strconv"
	"testing"
)

// Names can hold any character, also those that keys are made of.
func TestOddNamesStayApart(t *testing.T) {
	c := NewContext(nil)
	x := c.MkConst("x", c.MkUninterpretedSort("a()Int"))
	y := c.MkConst("x()U:a", c.IntSort())
	if x == y || x.Decl == y.Decl || y.Sort != c.IntSort() {
		t.Errorf("%s of sort %s is taken for %s of sort %s", y.Decl.Name, y.Sort, x.Decl.Name, x.Sort)
	}
	if x != c.MkConst("x", x.Sort) || y != c.MkConst("x()U:a", c.IntSort()) {
		t.Error("the same constant is made twice")
	}

	f := c.MkOther("f", c.IntSort(), nil, y)
	g := c.MkOther("f|a"+strconv.FormatUint(y.ID(), 10), c.IntSort(), nil)
	if f == g || len(g.Args) != 0 {
		t.Errorf("%s is taken for %s", g.Name, f)
	}
}
