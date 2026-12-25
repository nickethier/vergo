package core_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// An element that is read through its address must be the one that Go reads. The
// native results show that the rejected functions see the new element.
func TestStaleElements(t *testing.T) {
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod": "module example.org/stale\n\ngo 1.26\n",
		"stale.go": `package stale

type Tag struct{ N, M int64 }
type Tags []Tag

func (t *Tags) Only(x Tag) { *t = append((*t)[:0], x) }
func (t *Tags) Push(x Tag) { *t = append(*t, x) }
func only(t []Tag, x Tag) []Tag { return append(t[:0], x) }

func Unused(t []Tag) int64   { p := &t[0]; t = append(t[:0], Tag{7, 7}); return p.N }
func Used(t []Tag) int64     { p := &t[0]; t = append(t[:0], Tag{7, 7}); return p.N + int64(len(t)) }
func Method(t Tags) int64    { p := &t[0]; t.Only(Tag{7, 7}); return p.N }
func Called(t []Tag) int64   { p := &t[0]; t = only(t, Tag{7, 7}); return p.N }
func Branch(t []Tag, b bool) int64 {
	p := &t[0]
	if b {
		t = append(t[:0], Tag{7, 7})
	}
	return p.N
}

func Before(t []Tag) int64   { n := t[0].N; t = append(t[:0], Tag{7, 7}); return n }
func After(t []Tag) int64    { t = append(t[:0], Tag{7, 7}); p := &t[0]; return p.N }
func Longer(t Tags) int64    { p := &t[0]; t.Push(Tag{7, 7}); return p.N }
func Kept(t []Tag) (n int64) {
	var out []Tag
	for i := range t {
		p := &t[i]
		if p.M > 2 {
			out = append(out, *p)
		}
		n += p.N
	}
	return n + int64(len(out))
}
`,
		"stale_test.go": `package stale

import "testing"

func TestStale(t *testing.T) {
	one := func() []Tag { return []Tag{{1, 3}} }
	for i, n := range []int64{Unused(one()), Used(one()) - 1, Method(one()), Called(one()), Branch(one(), true)} {
		if n != 7 {
			t.Errorf("%d: got %d", i, n)
		}
	}
	for i, n := range []int64{Before(one()), After(one()) - 6, Longer(one()), Kept(one()) - 1} {
		if n != 1 {
			t.Errorf("%d: got %d", i, n)
		}
	}
}
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	runNativeFixture(t, dir, "TestStale")
	for _, name := range []string{"Unused", "Used", "Method", "Called", "Branch"} {
		if _, err := core.Load(dir, ".", name); err == nil || !strings.Contains(err.Error(), "that a call may have overwritten") {
			t.Errorf("%s: got %v", name, err)
		}
	}
	tag := core.Value{Fields: []core.Value{{Word: 1}, {Word: 3}}}
	tags := core.Value{Fields: []core.Value{tag}}
	for name, want := range map[string]uint64{"Before": 1, "After": 7, "Longer": 1} {
		got, err := core.Execute(evalLoad(t, dir, ".", name), []core.Value{tags})
		if err != nil || got.Status != core.Returned || got.Results[0].Word != want {
			t.Errorf("%s: got %+v %v", name, got, err)
		}
	}
	evalLoad(t, dir, ".", "Kept")
}
