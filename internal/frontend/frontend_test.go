package frontend

import (
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

func module(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	files := map[string]string{
		"go.mod": "module example.org/frontendtest\n\ngo 1.26.0\n",
		"input.go": `package input

func Fits(c, u, r uint64) bool { return u <= c && r <= c-u }
func Guard(n,d uint64) bool { return d != 0 && n/d > 0 }
func Max() uint64 { return ^uint64(0) }
func Negate(x bool) bool { return !x }
func Choose(x,y uint64, b bool) uint64 {
 if b {x,y = y,x}
 return x-y
}
func Dead(x uint64) uint64 { _ = Negate(true); return x }
func Shift(x uint64) uint64 { return x<<1 }
func Loop(x uint64) uint64 { for x>0 {x--}; return x }
func Irreducible(x,y bool) bool {
 if x { goto B }
A: if y {goto B}; return x
B: if !x {goto A}; return y
}
type T uint64
func (T) Method() bool { return true }
func Named(x T) bool { return x==1 }
func Generic[X any]() bool { return true }
func Multi() (bool,bool) {return true,true}
func Bad() int { return 1 }
type Alias = uint64
func Aliased(x Alias) Alias {return x + 1}
func Hidden() bool {return len([]uint64{1,2}) == 2}
var g uint64
func Mutate(x uint64) uint64 { g = x; return x }
func Mod(x uint64) uint64 { return (x+1)*x%42 }
func DivDead(x uint64) uint64 { _ = 1/x; return x }
`,
		"other/other.go": "package other\n",
	}
	for path, data := range files {
		dest := filepath.Join(dir, path)
		if err := os.MkdirAll(filepath.Dir(dest), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(dest, []byte(data), 0644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func TestGuard(t *testing.T) {
	dir := module(t)
	p, err := Load(dir, ".", "Guard")
	if err != nil {
		t.Fatal(err)
	}
	if p.Package != "example.org/frontendtest" || p.Result != "bool" || !reflect.DeepEqual(p.Inputs, []string{"uint64", "uint64"}) {
		t.Fatalf("signature: %+v", p)
	}
	q, err := Load(dir, ".", "Guard")
	if err != nil || !reflect.DeepEqual(p, q) {
		t.Fatalf("unstable: %+v %v", q, err)
	}
	entry := p.Blocks[0]
	if entry.Term.Kind != "if" || len(entry.Term.Edges) != 2 {
		t.Fatalf("missing branch: %+v", entry)
	}
	yes, no := entry.Term.Edges[0], entry.Term.Edges[1]
	rhs, end := p.Blocks[yes.Target], p.Blocks[no.Target]
	if len(rhs.Ops) != 2 || rhs.Ops[0].Kind != "/" || len(rhs.Term.Edges) != 1 || rhs.Term.Edges[0].Target != no.Target {
		t.Fatalf("division not guarded: %+v", rhs)
	}
	if len(end.Params) != 1 || end.Term.Kind != "return" || end.Term.Value != end.Params[0].ID {
		t.Fatalf("join: %+v", end)
	}
	if !reflect.DeepEqual(rhs.Term.Edges[0].Args, []int{rhs.Ops[1].ID}) {
		t.Fatalf("rhs edge: %+v", rhs)
	}
	var found, ordinary bool
	for _, b := range p.Blocks {
		for _, op := range b.Ops {
			if !strings.HasPrefix(op.Pos, "input.go:") {
				t.Errorf("position: %+v", op)
			}
			if op.Kind != "const" {
				ordinary = true
				continue
			}
			if ordinary {
				t.Errorf("late constant: %+v", op)
			}
			if op.Value == "false" && reflect.DeepEqual(no.Args, []int{op.ID}) {
				found = true
			}
		}
	}
	if !found {
		t.Errorf("false edge: %+v", no)
	}
}

func TestChoose(t *testing.T) {
	p, err := Load(module(t), ".", "Choose")
	if err != nil {
		t.Fatal(err)
	}
	var xy, yx bool
	for _, block := range p.Blocks {
		for _, e := range block.Term.Edges {
			if reflect.DeepEqual(e.Args, []int{0, 1}) {
				xy = true
			}
			if reflect.DeepEqual(e.Args, []int{1, 0}) {
				yx = true
			}
		}
	}
	if !xy || !yx {
		t.Fatalf("incorrect phi arguments: %+v", p.Blocks)
	}
}

func TestScalar(t *testing.T) {
	dir := module(t)
	for fn, want := range map[string]string{"Aliased": "+", "Max": "const", "Negate": "!", "Mod": "%", "DivDead": "/", "Fits": "-"} {
		p, err := Load(dir, ".", fn)
		if err != nil {
			t.Fatal(err)
		}
		found := false
		for _, b := range p.Blocks {
			for _, op := range b.Ops {
				if op.Kind == want {
					found = true
				}
				if fn == "Max" && op.Value != "18446744073709551615" {
					t.Errorf("bad max: %+v", op)
				}
			}
		}
		if !found {
			t.Errorf("%s lacks %s: %+v", fn, want, p)
		}
	}
}

func TestReject(t *testing.T) {
	dir := module(t)
	for _, fn := range []string{"Shift", "Dead", "Loop", "Irreducible", "Named", "Generic", "Multi", "Bad", "Hidden", "Mutate"} {
		p, err := Load(dir, ".", fn)
		if p != nil || err == nil || !strings.Contains(err.Error(), "input.go:") {
			t.Errorf("%s: program=%+v, error=%v", fn, p, err)
		}
	}
	for _, fn := range []string{"Method", "Missing", "T"} {
		if _, err := Load(dir, ".", fn); err == nil {
			t.Errorf("accepted %s", fn)
		}
	}
	if _, err := Load(dir, "./...", "Fits"); err == nil {
		t.Error("accepted multiple packages")
	}
}
