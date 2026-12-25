package core

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// These functions once ended the whole scan. The first one keeps an element of a
// slice after a loop. The other one lends its struct to a function whose package
// has no SSA body yet.
func TestScanSurvives(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	for name, source := range map[string]string{
		"go.mod": "module example.org/scan\n\ngo 1.26\n",
		"b/b.go": `package b

import "sync"

type T struct {
	N    int
	mu   sync.Mutex
	all  map[string]*T
	next []*T
}

func Load(t *T, src []byte) ([]byte, error) {
	if t.all["x"] == nil {
		return nil, nil
	}
	return src, nil
}
`,
		"a/a.go": `package a

import "example.org/scan/b"

func Twice(t *b.T, name string, src []byte) error {
	out, err := b.Load(t, src)
	if err != nil || len(out) == 0 {
		return err
	}
	return nil
}

func Once(name string, n int) error {
	t := b.T{N: n}
	return Twice(&t, name, nil)
}

func Outer(t *b.T, src []byte) error { return Twice(t, "x", src) }

type field struct {
	name    string
	parents []string
}

type info struct{ fields []field }

type element struct{ space, name string }

type reader struct{ left int }

func (r *reader) next() (element, bool) {
	if r.left == 0 {
		return element{}, false
	}
	r.left--
	return element{name: "x"}, true
}

func (r *reader) value(f *field, e *element) error { return nil }

func (r *reader) path(t *info, parents []string, start *element) (bool, error) {
	recurse := false
Loop:
	for i := range t.fields {
		f := &t.fields[i]
		if len(f.parents) < len(parents) || f.name != "" && f.name != start.space {
			continue
		}
		for j := range parents {
			if parents[j] != f.parents[j] {
				continue Loop
			}
		}
		if len(f.parents) == len(parents) && f.name == start.name {
			return true, r.value(f, start)
		}
		if len(f.parents) > len(parents) && f.parents[len(parents)] == start.name {
			recurse = true
			parents = f.parents[:len(parents)+1]
			break
		}
	}
	if !recurse {
		return false, nil
	}
	for {
		e, ok := r.next()
		if !ok {
			return true, nil
		}
		if _, err := r.path(t, parents, &e); err != nil {
			return true, err
		}
	}
}
`,
	} {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	report, err := Discover(dir)
	if err != nil {
		t.Fatal(err)
	}
	for _, p := range report.Packages {
		for _, s := range p.Symbols {
			if s.Blocker != nil && strings.HasPrefix(s.Blocker.Message, crashMessage) {
				t.Errorf("%s: %s", s.QualifiedName, s.Blocker.Message)
			}
		}
	}
}
