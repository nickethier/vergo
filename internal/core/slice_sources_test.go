package core

import (
	"bytes"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

// A Go release that changes the source of these functions fails here. Vergo then
// reads them as they are and rejects code that uses them.
func TestSliceSources(t *testing.T) {
	ps, err := packages.Load(&packages.Config{Mode: packages.NeedFiles}, slicePackage)
	if err != nil || len(ps) != 1 {
		t.Fatal(ps, err)
	}
	for _, name := range ps[0].GoFiles {
		if filepath.Base(name) != "slices.go" {
			continue
		}
		src, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		edited := editedSlices(src)
		if bytes.Equal(edited, src) {
			t.Fatal("package slices of this Go release has changed")
		}
		if bytes.Count(edited, []byte("\n")) != bytes.Count(src, []byte("\n")) {
			t.Error("the edited source has other line numbers")
		}
		if again := editedSlices(edited); !bytes.Equal(again, edited) {
			t.Error("an edit of the edited source")
		}
		return
	}
	t.Fatal("no slices.go")
}

// The library proof slices-compact-func-short is about the body that Vergo puts in
// place of slices.CompactFunc. This ties the two together. The body for
// slices.Compact is the same with == as the comparison. The variable
// has another name there, because Vergo takes vergoOld for a sign of its own code.
func TestCompactShort(t *testing.T) {
	file, err := parser.ParseFile(token.NewFileSet(), "../../stdlib/slices/compact/short.go", nil, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	found := ""
	for _, d := range file.Decls {
		if f, ok := d.(*ast.FuncDecl); ok && f.Name.Name == "Short" {
			// The first line declares eq, which CompactFunc gets from its caller.
			found = sourceKey(&ast.BlockStmt{List: f.Body.List[1:]})
		}
	}
	short := sliceSources["CompactFunc"].body
	if found != strings.ReplaceAll(builderKey(short), "vergoOld", "old") {
		t.Errorf("Short in stdlib/slices/compact is not what Vergo uses:\n%s", short)
	}
	withEqual := strings.Replace(sliceSources["Compact"].body, "x != vergoOld[i-1]", "!eq(x, vergoOld[i-1])", 1)
	if withEqual != short {
		t.Errorf("the body for Compact is not the one for CompactFunc with ==:\n%s", withEqual)
	}
}
