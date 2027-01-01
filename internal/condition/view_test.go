package condition

import (
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/condition/testdata/views"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

const viewPattern = "./testdata/views"

func TestViewSafety(t *testing.T) {
	sel := mc.Selection{Patterns: []string{viewPattern}}
	p, err := Safety(t.Context(), ".", sel)
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Gaps) != 0 || len(p.Sites) != 6 || len(p.Sources) != 6 {
		t.Fatalf("sites %v gaps %v", p.Sites, p.Gaps)
	}
	if err := p.Validate(t.Context(), ".", sel); err != nil {
		t.Fatal(err)
	}
	body, err := os.ReadFile(viewPattern + "/views.go")
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(string(body), "\n")
	byName := map[string]SafetySite{}
	for _, s := range p.Sites {
		position := s.At
		token := map[string]string{"index": "[", "slice": "[", "deref": "*"}[s.Operation]
		if s.Owner.Name == "Process" {
			token = "("
		}
		if token == "" || position.File != "views.go" || position.Line <= 0 || position.Line > len(lines) || position.Column <= 0 || strings.LastIndex(lines[position.Line-1], token)+1 != position.Column {
			t.Fatalf("wrong operation position: %+v", s)
		}
		byName[s.Owner.Name] = s
	}
	for name, inputs := range map[string][]string{
		"Lookup":  {"len(xs)", "cap(xs)", "i"},
		"First":   {"len(xs)", "cap(xs)"},
		"Window":  {"len(xs)", "cap(xs)", "lo", "hi"},
		"Deref":   {"p == nil"},
		"Guarded": {"len(xs)", "cap(xs)"},
		"Process": {"len(xs)", "cap(xs)"},
	} {
		s := byName[name]
		header := 2
		if name == "Deref" {
			header = 0
		}
		if !slices.Equal(s.Inputs, inputs) || s.Admissible != header {
			t.Fatalf("%s input layout: %+v", name, s)
		}
	}
	check := func(name string, fn func(), inputs ...uint64) {
		t.Helper()
		ok, err := byName[name].Goal.Eval(inputs)
		if want := nativeSafe(fn); err != nil || ok != want {
			t.Fatalf("%s %v: logical %v, %v; native %v", name, inputs, ok, err, want)
		}
	}
	// Nil and empty headers permit zero-length slicing. Neither permits
	// indexing. Spare capacity permits reslicing past the original length.
	for _, xs := range [][]uint64{nil, {}, make([]uint64, 0, 2), {5}, make([]uint64, 1, 3), {1, 2, 3}} {
		n, c := uint64(len(xs)), uint64(cap(xs))
		check("First", func() { views.First(xs) }, n, c)
		check("Guarded", func() { views.Guarded(xs) }, n, c)
		check("Process", func() { views.Process(xs) }, n, c)
		bounds := []uint64{0, 1, n, c, c + 1, ^uint64(0)}
		for _, i := range bounds {
			check("Lookup", func() { views.Lookup(xs, i) }, n, c, i)
			for _, hi := range bounds {
				check("Window", func() { views.Window(xs, i, hi) }, n, c, i, hi)
			}
		}
	}
	check("Deref", func() { views.Deref(nil) }, 1)
	check("Deref", func() { views.Deref(new(uint64)) }, 0)
	p.Sites[0].Admissible++
	if err := p.Validate(t.Context(), ".", sel); err == nil {
		t.Fatal("accepted changed admissibility")
	}
}

func TestViewHeaderWidth(t *testing.T) {
	for arch, bits := range map[string]uint8{"386": 32, "amd64": 64} {
		p, err := Safety(t.Context(), ".", mc.Selection{Patterns: []string{viewPattern}, GOOS: "linux", GOARCH: arch})
		if err != nil {
			t.Fatal(err)
		}
		i := slices.IndexFunc(p.Sites, func(s SafetySite) bool { return s.Owner.Name == "Lookup" })
		if i < 0 {
			t.Fatalf("missing Lookup: %+v", p.Gaps)
		}
		max := uint64(1)<<(bits-1) - 1
		// The failing index is suppressed only for impossible headers.
		for _, row := range []struct {
			n, c uint64
			want bool
		}{{0, max, false}, {0, max + 1, true}, {1, 0, true}, {max, max, false}} {
			if ok, err := p.Sites[i].Goal.Eval([]uint64{row.n, row.c, row.n}); err != nil || ok != row.want {
				t.Fatalf("%s: %v, got %v, %v", arch, row, ok, err)
			}
		}
	}
}

func TestViewUnsupported(t *testing.T) {
	p, err := Safety(t.Context(), ".", mc.Selection{Patterns: []string{viewPattern + "/blocked"}})
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Gaps) != 7 || len(p.Sites) != 0 || len(p.Sources) != 0 {
		t.Fatalf("partial view escaped: %+v", p)
	}
}
