package loop_test

import (
	"context"
	"errors"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/examples/search"
	"github.com/nickethier/vergo/internal/loop"
	fixtures "github.com/nickethier/vergo/internal/loop/testdata/search"
)

const fixturePkg = "./testdata/search"

type fixture struct {
	pkg, name string
	native    func([]uint64, uint64) int
}

var variants = []fixture{
	{"../../examples/search", "LowerBound", search.LowerBound},
	{fixturePkg, "Third", fixtures.Third},
	{fixturePkg, "UpperBound", fixtures.UpperBound},
	{fixturePkg, "PastEnd", fixtures.PastEnd},
	{fixturePkg, "BeforeStart", fixtures.BeforeStart},
}

func load(t *testing.T, pkg, name string) *loop.Program {
	t.Helper()
	p, err := loop.Load(".", pkg, name)
	if err != nil {
		t.Fatal(err)
	}
	if err := loop.Validate(p); err != nil {
		t.Fatal(err)
	}
	return p
}

// Compare against compiled Go. Only bounds panics are expected here.
func (f fixture) oracle(xs []uint64, key uint64) (value int, invalid bool) {
	defer func() {
		if p := recover(); p != nil {
			if e, ok := p.(runtime.Error); !ok || !strings.Contains(e.Error(), "index out of range") {
				panic(p)
			}
			invalid = true
		}
	}()
	return f.native(xs, key), false
}

type input struct {
	xs  []uint64
	key uint64
}

var probes = []input{
	{nil, 0}, {[]uint64{}, 1},
	{[]uint64{1}, 0}, {[]uint64{1}, 1}, {[]uint64{1}, 2},
	{[]uint64{1, 3, 3, 9}, 3}, {[]uint64{1, 3, 3, 9}, 7},
	{[]uint64{9, 2, 5, 1}, 4},
	{[]uint64{0, 1 << 63, math.MaxUint64}, math.MaxUint64},
	{[]uint64{0, 1 << 63, math.MaxUint64}, 1 << 63},
}

func TestDifferential(t *testing.T) {
	for _, f := range variants {
		t.Run(f.name, func(t *testing.T) {
			p := load(t, f.pkg, f.name)
			check := func(xs []uint64, key uint64) {
				want, invalid := f.oracle(xs, key)
				got, err := loop.Eval(p, xs, key)
				if invalid {
					if !errors.Is(err, loop.ErrInvalid) {
						t.Fatalf("%v key=%d: native bounds panic, IR (%d, %v)", xs, key, got, err)
					}
				} else if err != nil || got != want {
					t.Fatalf("%v key=%d: native %d, IR (%d, %v)", xs, key, want, got, err)
				}
			}
			eachInput(check)
		})
	}
}

func TestMutations(t *testing.T) {
	xs := []uint64{1, 3, 3, 9}
	if search.LowerBound(xs, 3) != 1 || fixtures.UpperBound(xs, 3) != 3 {
		t.Fatal("tie mutant no longer distinguishes first match from first greater")
	}
	p := load(t, fixturePkg, "Stalled")
	if _, err := loop.Eval(p, []uint64{1}, 2); !errors.Is(err, loop.ErrFuel) {
		t.Fatalf("expected exhausted fuel, got %v", err)
	}
	if v, err := loop.Eval(p, []uint64{1}, 1); err != nil || v != 0 {
		t.Fatalf("terminating input returned (%d, %v)", v, err)
	}
}

func TestUnsupportedLoops(t *testing.T) {
	for _, name := range []string{"Writes", "Ignored", "VariableDivisor"} {
		t.Run(name, func(t *testing.T) {
			p, err := loop.Load(".", fixturePkg, name)
			if err == nil && loop.Validate(p) == nil {
				t.Fatalf("accepted unsupported %s", name)
			}
		})
	}
}

func leanCheck(t *testing.T, bin, name string, source string) {
	t.Helper()
	path := filepath.Join(t.TempDir(), name+".lean")
	if err := os.WriteFile(path, []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	if out, err := exec.CommandContext(ctx, bin, path).CombinedOutput(); err != nil {
		t.Fatalf("Lean: %v\n%s\n%s", err, out, source)
	}
}

func TestGeneratedLean(t *testing.T) {
	bin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("requires Lean")
	}
	for _, f := range variants {
		t.Run(f.name, func(t *testing.T) {
			model, err := loop.Render(load(t, f.pkg, f.name))
			if err != nil {
				t.Fatal(err)
			}
			var src strings.Builder
			src.WriteString(model + "\n")
			for _, i := range probes {
				want, invalid := f.oracle(i.xs, i.key)
				rhs := fmt.Sprintf("some %d", want)
				if invalid {
					rhs = "none"
				}
				list := strings.Join(strings.Fields(strings.Trim(fmt.Sprint(i.xs), "[]")), ", ")
				fmt.Fprintf(&src, "example : implementation [%s] %d = %s := by decide\n", list, i.key, rhs)
			}
			leanCheck(t, bin, f.name, src.String())
		})
	}
	t.Run("Stalled", func(t *testing.T) {
		model, err := loop.Render(load(t, fixturePkg, "Stalled"))
		if err != nil {
			t.Fatal(err)
		}
		leanCheck(t, bin, "Stalled", model+"\nexample : implementation [1] 2 = none := by decide\nexample : implementation [1] 1 = some 0 := by decide\n")
	})
}

func eachInput(check func([]uint64, uint64)) {
	for _, i := range probes {
		check(i.xs, i.key)
	}
	// Include unsorted arrays. Execution fidelity must hold even when
	// the algorithmic sortedness precondition is false.
	var enumerate func([]uint64)
	enumerate = func(xs []uint64) {
		for _, key := range []uint64{0, 1, 2, 1 << 63, math.MaxUint64} {
			check(xs, key)
		}
		if len(xs) < 4 {
			for _, v := range []uint64{0, 1, math.MaxUint64} {
				enumerate(append(xs, v))
			}
		}
	}
	enumerate(nil)
}

func TestStdlibIndex(t *testing.T) {
	p, err := loop.LoadIndex(".", "slices", "Index")
	if err != nil {
		t.Fatal(err)
	}
	eachInput(func(xs []uint64, k uint64) {
		got, err := loop.Eval(p, xs, k)
		if want := slices.Index(xs, k); err != nil || got != want {
			t.Fatalf("Index(%v,%d): got %d, %v; want %d", xs, k, got, err, want)
		}
	})
}

func TestIndexRejectsVariants(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.org/scan\ngo 1.26\n"), 0600); err != nil {
		t.Fatal(err)
	}
	const good = "func Scan(s []uint64,v uint64) int {for i:=range s {if v==s[i] {return i}};return -1}"
	src := "package scan\n" + good + "\n"
	for i, m := range [][2]string{{"==", "!="}, {"-1", "0"}, {"return i", "return i+1"}, {"if v", "s[i]=v; if v"}, {"s[i]", "s[0]"}} {
		src += strings.Replace(strings.Replace(good, "Scan", fmt.Sprintf("Bad%d", i), 1), m[0], m[1], 1) + "\n"
	}
	if err := os.WriteFile(filepath.Join(dir, "scan.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := loop.LoadIndex(dir, ".", "Scan"); err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 5; i++ {
		if _, err := loop.LoadIndex(dir, ".", fmt.Sprintf("Bad%d", i)); err == nil {
			t.Fatal("accepted mutant", i)
		}
	}
}
