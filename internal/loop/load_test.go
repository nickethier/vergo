package loop

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func loopModule(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	write := func(name, body string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0644); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module example.org/looptest\n\ngo 1.26.0\n")
	// Reverse the order of loop variables. Slot assignments must follow
	// initial values rather than names or phi positions.
	base := `
func Search(data []uint64, n uint64) int {
 x,y:=len(data),0
 for y<x {
  pivot:=y+(x-y)/2
  if data[pivot]<n {y=pivot+1} else {x=pivot}
 }
 return y
}
`
	src := "package test\n" + base
	for _, c := range []struct{ name, old, new string }{
		{"Ties", "]<n", "]<=n"},
		{"Stall", "y=pivot+1", "y=pivot"},
		{"DeadRead", "if data", "_ = data[x]; if data"},
		{"DeadAdd", "if data", "_ = x + 1; if data"},
		{"Hoist", "for y<x", "_ = data[x]; for y<x"},
		{"Reorder", "if data[pivot]<n", "a:=data[pivot]; b:=data[y]; if b<a"},
		{"ExtraLoop", "if data", "for y>5 { y-- }; if data"},
		{"Mutation", "if data", "data[y]=n; if data"},
		{"WrongInit", "len(data),0", "len(data),1"},
		{"BadDiv", "/2", "/x"},
		{"Call", "if data", "_ = Search(data,n); if data"},
	} {
		src += strings.Replace(strings.Replace(base, "Search", c.name, 1), c.old, c.new, 1)
	}
	src += "func WrongType(xs []uint64,n int) int{return n}\n"
	write("search.go", src)
	return dir
}

func TestLoadSearch(t *testing.T) {
	dir := loopModule(t)
	t.Setenv("GOPACKAGESDRIVER", filepath.Join(dir, "missing-driver"))
	for _, arch := range []struct {
		name string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Setenv("GOOS", "linux")
		t.Setenv("GOARCH", arch.name)
		for _, name := range []string{"Search", "Ties", "Stall"} {
			p, err := Load(dir, ".", name)
			if err != nil {
				t.Fatalf("%s: %v", name, err)
			}
			if p.Version != 1 || p.Function != name || p.Package != "example.org/looptest" || p.Bits != arch.bits {
				t.Fatalf("metadata: %+v", p)
			}
			h := p.Step
			if h.Kind != "branch" || h.Cond.X.Kind != "lo" || h.Cond.Y.Kind != "hi" || h.No.Kind != "return" || h.No.A.Kind != "lo" {
				t.Fatalf("bad header %+v", h)
			}
			b := h.Yes
			op := "<"
			if name == "Ties" {
				op = "<="
			}
			if b.Cond.Kind != op || b.Cond.Y.Kind != "key" || b.Cond.X.Kind != "read" {
				t.Fatalf("bad predicate %+v", b.Cond)
			}
			pivot := b.Cond.X.X
			if b.Yes.Kind != "next" || b.No.Kind != "next" || b.Yes.B.Kind != "hi" || b.No.A.Kind != "lo" || b.No.B != pivot {
				t.Fatal("wrong edge assignments")
			}
			if name == "Stall" {
				if b.Yes.A != pivot {
					t.Fatal("stall edge was changed")
				}
			} else if b.Yes.A.Kind != "+" || b.Yes.A.X != pivot || b.Yes.A.Y.Value != "1" {
				t.Fatal("missing progress step")
			}
		}
	}
}

func TestLoadReject(t *testing.T) {
	dir := loopModule(t)
	for _, name := range []string{"DeadRead", "DeadAdd", "Hoist", "Reorder", "ExtraLoop", "Mutation", "WrongInit", "BadDiv", "Call", "WrongType"} {
		p, err := Load(dir, ".", name)
		if err == nil || p != nil || !strings.Contains(err.Error(), "search.go:") {
			t.Errorf("%s: got %+v, %v", name, p, err)
		}
	}
}
