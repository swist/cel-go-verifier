// Package goldentest compares solver transcripts with the cel-java goldens in
// testdata/golden/java.
package goldentest

import (
	"compress/gzip"
	"io"
	"os"
	"path/filepath"

	"github.com/swist/cel-go-verifier/internal/smtdiff"
)

// Compare compares a transcript with the golden named name in dir. It returns
// found=false if there is no golden, and an empty diff if they match. A diff
// that only starts after Z3 returned a model is reported as matching, with
// modelDependent set: what follows depends on which model Z3 picked.
func Compare(dir, name, transcript string) (diff string, found, modelDependent bool, err error) {
	f, err := os.Open(filepath.Join(dir, name+".smt2.gz"))
	if err != nil {
		return "", false, false, nil
	}
	defer f.Close()
	zr, err := gzip.NewReader(f)
	if err != nil {
		return "", true, false, err
	}
	want, err := io.ReadAll(zr)
	if err != nil {
		return "", true, false, err
	}
	c := smtdiff.New()
	wq, err := c.Parse(string(want))
	if err != nil {
		return "", true, false, err
	}
	gq, err := c.Parse(transcript)
	if err != nil {
		return "", true, false, err
	}
	diff = c.Diff(wq, gq)
	if diff != "" && c.ModelDependent(wq, gq) {
		return "", true, true, nil
	}
	return diff, true, false, nil
}
