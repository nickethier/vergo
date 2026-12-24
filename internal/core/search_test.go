package core_test

import (
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const byteSearchFixture = "../../testdata/conformance/m60_searches"

// Compare the assumed results of Go's byte searches with the compiled searches,
// which use vector instructions for the longer strings.
func TestSearches(t *testing.T) {
	checkTexts(t, byteSearchFixture, "searches", "TestNativeSearches", map[string]int{
		"Multiline": 35, "Setting": 35, "Lines": 35, "Base": 35, "Dotted": 35, "Listed": 35,
		"Both": 35, "Everywhere": 35, "First": 35, "Fields": 35, "Position": 140,
	})
}

// Only functions that reach a search name its assumption, once for each
// function that calls the assembly.
func TestSearchAssumptions(t *testing.T) {
	for name, want := range map[string][]string{
		"Multiline":  {"/internal/stringslite.IndexByte"},
		"Lines":      {"/strings.Count"},
		"Position":   {"/internal/stringslite.IndexByte"},
		"Everywhere": nil,
	} {
		t.Run(name, func(t *testing.T) {
			var got []string
			assumptions := core.ModelAssumptions([]*core.Program{evalLoad(t, byteSearchFixture, ".", name)})
			for _, key := range slices.Sorted(maps.Keys(assumptions)) {
				if !strings.HasSuffix(key, ".search") {
					continue
				}
				path := strings.TrimSuffix(key, ".search")
				got = append(got, path[strings.LastIndex(path, "Callee0")+len("Callee0"):])
				if text := assumptions[key]; !strings.Contains(text, "IndexByteString or CountString of internal/bytealg") {
					t.Errorf("unclear assumption: %s", text)
				}
			}
			if !slices.Equal(got, want) {
				t.Fatalf("got %q, want %q", got, want)
			}
		})
	}
}
