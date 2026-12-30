package compact

import (
	"flag"
	"go/ast"
	"go/parser"
	"go/token"
	"math/rand/v2"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
)

var update = flag.Bool("update", false, "write compact.go")

type edit struct{ old, new, why string }

var edits = []edit{
	{`func CompactFunc[S ~[]E, E any](s S, eq func(E, E) bool) S {
`, `func Original(list S, rel []bool, width uint32) S {
	eq := func(a, b uint32) bool { return related(a, b, rel, width) }
	s := append(S(nil), list...)
`, "Vergo checks one type of element at a time, and a comparison that it knows. The function works on a copy, because Vergo allows writes only to memory that nothing else uses. The code never asks for the capacity of s, so it does the same with the copy."},
	{`			s2 := s[k:]
			for k2 := 1; k2 < len(s2); k2++ {
				if !eq(s2[k2], s2[k2-1]) {
					s[k] = s2[k2]
`, `			from := k
			for k2 := 1; k2 < len(s)-from; k2++ {
				if !eq(s[from+k2], s[from+k2-1]) {
					s[k] = s[from+k2]
`, "Vergo allows no second name for memory that the function writes to. s2 is the part of s from the first k on, so s2[i] is s[from+i], and it has len(s)-from elements. The loop changes k, but not from. Every read is still from the memory that the loop writes to."},
	{`			clear(s[k:]) // zero/nil out the obsolete elements, for GC
`, `			for i := range s[k:] {
				s[k+i] = 0
			}
`, "This is what clear does. Vergo has no model of clear for a slice."},
}

// declaration returns the source of a function of package slices, without the
// comment above it.
func declaration(t *testing.T, name string) string {
	t.Helper()
	src, err := os.ReadFile(filepath.Join(runtime.GOROOT(), "src", "slices", "slices.go"))
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "slices.go", src, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range f.Decls {
		if d, ok := d.(*ast.FuncDecl); ok && d.Name.Name == name {
			return string(src[fset.Position(d.Pos()).Offset:fset.Position(d.End()).Offset])
		}
	}
	t.Fatalf("package slices has no %s", name)
	return ""
}

func edited(t *testing.T, text string, edits []edit) string {
	t.Helper()
	for _, e := range edits {
		if n := strings.Count(text, e.old); n != 1 {
			t.Fatalf("Go's source has this %d times, not once:\n%s\nin\n%s", n, e.old, text)
		}
		text = strings.Replace(text, e.old, e.new, 1)
	}
	return text
}

// Vergo proves something about compact.go. This ties it to the source of the
// installed Go release.
func TestSource(t *testing.T) {
	text := "// Made from CompactFunc in Go's slices/slices.go by compact_test.go. Do not edit.\n\npackage compact\n\n" +
		edited(t, declaration(t, "CompactFunc"), edits) + "\n"
	if *update {
		if err := os.WriteFile("compact.go", []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	got, err := os.ReadFile("compact.go")
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != text {
		t.Errorf("compact.go is not what this Go release gives:\n%s", text)
	}
}

// Compact is CompactFunc with == as the comparison, so the proof covers it too.
func TestCompactSource(t *testing.T) {
	got := edited(t, declaration(t, "Compact"), []edit{
		{old: `func Compact[S ~[]E, E comparable](s S) S {`, new: `func CompactFunc[S ~[]E, E any](s S, eq func(E, E) bool) S {`},
		{old: `s[k] == s[k-1]`, new: `eq(s[k], s[k-1])`},
		{old: `s2[k2] != s2[k2-1]`, new: `!eq(s2[k2], s2[k2-1])`},
	})
	if want := declaration(t, "CompactFunc"); got != want {
		t.Errorf("Compact is not CompactFunc with ==:\n%s\nCompactFunc is\n%s", got, want)
	}
}

// Both functions return what Go's slices.CompactFunc returns.
func TestSame(t *testing.T) {
	const width = 4
	random := rand.New(rand.NewPCG(1, 2))
	for range 200_000 {
		// A short table leaves some pairs out.
		rel := make([]bool, random.IntN(width*width+1))
		for i := range rel {
			rel[i] = random.IntN(2) == 0
		}
		list := make(S, random.IntN(12))
		for i := range list {
			list[i] = random.Uint32N(width)
		}
		want := slices.CompactFunc(slices.Clone(list), func(a, b uint32) bool {
			at := int(a*width + b)
			return at < len(rel) && rel[at]
		})
		if got := Original(slices.Clone(list), rel, width); !slices.Equal(got, want) {
			t.Fatalf("Original(%v, %v) = %v, Go returns %v", list, rel, got, want)
		}
		if got := Short(slices.Clone(list), rel, width); !slices.Equal(got, want) {
			t.Fatalf("Short(%v, %v) = %v, Go returns %v", list, rel, got, want)
		}

		equal := make([]bool, width*width)
		for i := range width {
			equal[i*width+i] = true
		}
		want = slices.Compact(slices.Clone(list))
		if got := Original(slices.Clone(list), equal, width); !slices.Equal(got, want) {
			t.Fatalf("Original(%v) with == is %v, slices.Compact returns %v", list, got, want)
		}
	}
}
