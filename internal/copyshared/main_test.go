package main

import (
	"bytes"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"testing"
)

func TestCopiesAreCurrent(t *testing.T) {
	const root = "../.."
	want, err := generate(root)
	if err != nil {
		t.Fatal(err)
	}
	const fix = "Change the original and run go run ./internal/copyshared"
	for _, name := range slices.Sorted(maps.Keys(want)) {
		if got, err := os.ReadFile(filepath.Join(root, name)); err != nil || !bytes.Equal(got, want[name]) {
			t.Errorf("%s is out of date. %s", name, fix)
		}
	}
	for _, dir := range copies {
		names, err := filepath.Glob(filepath.Join(root, dir, "*.go"))
		if err != nil {
			t.Fatal(err)
		}
		for _, name := range names {
			rel, err := filepath.Rel(root, name)
			if err != nil {
				t.Fatal(err)
			}
			if want[filepath.ToSlash(rel)] == nil {
				t.Errorf("%s has no original. %s", rel, fix)
			}
		}
	}
}
