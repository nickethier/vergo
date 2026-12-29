package core

import (
	"bytes"
	"os"
	"path/filepath"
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
