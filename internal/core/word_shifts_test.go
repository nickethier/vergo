package core_test

import (
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestMachineWordShifts(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	const source = `package probe
	type Word struct { N uint64 }
	func Part(w Word, n int) (Word, int) { return Word{^w.N >> n}, n + 1 }
	func Shift(w Word, n int, m uint64, on bool) (Word, bool) {
		if !on { return w, false }
		a, next := Part(w, n)
		b, _ := Part(a, next)
		_ = w.N << (n - 1)
		return Word{b.N << m}, true
	}
	func Signed(w Word, n uint64) (int, int) { return int(w.N) >> n, int(w.N) << n }
	`
	for name, body := range map[string]string{"go.mod": testutil.GoMod("probe"), "shift.go": source} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, dir, ".", "Shift")
			w := uint64(5)
			for _, tc := range []struct {
				n  int64
				m  uint64
				on bool
			}{{-1, 0, false}, {-1, 0, true}, {0, 0, true}, {1, 2, true}, {64, 64, true}, {64, math.MaxUint64, true}} {
				args := []core.Value{fields(w), {Word: uint64(tc.n)}, {Word: tc.m}, {Word: bitWord(tc.on)}}
				if tc.on && tc.n <= 0 {
					checkEval(t, p, args, core.ErrPanic)
					continue
				}
				want := w
				if tc.on {
					want = (^(^w >> tc.n) >> (tc.n + 1)) << tc.m
				}
				got, err := core.Eval(p, args)
				if err != nil || !reflect.DeepEqual(got, []core.Value{fields(want), {Word: bitWord(tc.on)}}) {
					t.Fatalf("%+v: got %v, %v", tc, got, err)
				}
			}
			signed := evalLoad(t, dir, ".", "Signed")
			checkEval(t, signed, []core.Value{fields(math.MaxUint64), {Word: math.MaxUint64}}, nil, math.MaxUint64, 0)
			if _, err := exec.LookPath("lean"); err == nil {
				for model, probes := range map[*core.Program]string{
					p: `
example : implementation ⟨5⟩ (-1) 0 false = .done (⟨5⟩, false) := by decide
example : implementation ⟨5⟩ (-1) 0 true = .panic := by decide
example : implementation ⟨5⟩ 0 0 true = .panic := by decide
example : implementation ⟨5⟩ 1 2 true = .done (⟨9223372036854775808⟩, true) := by decide
example : implementation ⟨5⟩ 64 18446744073709551615 true = .done (⟨0⟩, true) := by decide
`,
					signed: fmt.Sprintf("\nexample : implementation ⟨%d⟩ %d = (-1, 0) := by decide\n", uint64(math.MaxUint64), uint64(math.MaxUint64)),
				} {
					lean, err := core.Render(model, "auto")
					if err != nil {
						t.Fatal(err)
					}
					if _, out, err := check.Run(lean + probes + "\ntheorem checked : Agreement := validated\n#print axioms checked\n"); err != nil {
						t.Fatalf("%s: %v\n%s", model.Function, err, out)
					}
				}
			}
			part := p.Callees[0]
			part.Entry.Checks = slices.DeleteFunc(part.Entry.Checks, func(e *core.Expr) bool { return e.Op == ">>" })
			if _, err := core.Render(p, "auto"); err == nil {
				t.Fatal("compiled a signed shift without its dominating panic check")
			}
		})
	}
}
