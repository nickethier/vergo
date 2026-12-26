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

const textSearchFixture = "../../testdata/conformance/m90_texts"

// Compare the assumed result of strings.Index with the compiled function, which
// changes its algorithm with the length of both strings.
// The searches are two tests, because CI cannot split one across runners.
func TestTextSearches(t *testing.T) {
	checkTexts(t, textSearchFixture, "texts", "TestNativeTexts", map[string]int{
		"Absolute": 147, "Scheme": 147, "At": 147, "Accented": 147,
	})
}

func TestLongerTextSearches(t *testing.T) {
	checkTexts(t, textSearchFixture, "texts", "TestNativeTexts", map[string]int{
		"Sentence": 147, "Both": 147, "Breaks": 77, "Fields": 77,
	})
}

func TestTextSearchAssumptions(t *testing.T) {
	for _, name := range []string{"Absolute", "Breaks", "Fields"} {
		p := evalLoad(t, textSearchFixture, ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			found := 0
			for key, text := range core.ModelAssumptions([]*core.Program{p}) {
				if strings.HasSuffix(key, ".strings.Index") && strings.Contains(text, "It assumes that it returns the first position of the text, or -1") {
					found++
				}
			}
			if found != 1 {
				t.Errorf("%s names the assumption %d times", name, found)
			}
		}
	}
}

// Restored IR cannot extend the assumption to a text of another kind.
func TestTextSearchNeedsLongerText(t *testing.T) {
	for _, value := range []string{"", "3a", "3a2f2f"} {
		p := evalLoad(t, textSearchFixture, ".", "Absolute")
		found := false
		var visit func(e *core.Expr)
		visit = func(e *core.Expr) {
			if e == nil {
				return
			}
			if e.Op == "index-text" {
				e.Args[1].Value, found = value, true
			}
			for _, a := range e.Args {
				visit(a)
			}
		}
		callee := p
		for len(callee.Callees) != 0 {
			callee = callee.Callees[0]
		}
		var walk func(n *core.Node)
		walk = func(n *core.Node) {
			if n == nil {
				return
			}
			for _, e := range n.Values {
				visit(e)
			}
		}
		walk(callee.Entry)
		if !found {
			t.Fatal("no search")
		}
		if err := core.Validate(p); (err == nil) != (len(value) >= 4) {
			t.Errorf("text %q: %v", value, err)
		}
	}
}
