// Package differential compares compiled Go to two independent consumers of
// Vergo IR. The oracle is always the compiled fixture, never another backend.
package differential

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/differential/testdata/scalars"
	"github.com/nickethier/vergo/internal/frontend"
	"github.com/nickethier/vergo/internal/ir"
	"github.com/nickethier/vergo/internal/lean"
)

type fixture struct {
	name string
	fn   any // Either func(uint64, uint64, bool) uint64 or its bool-result counterpart.
}

var fixtures = []fixture{
	{"Arithmetic", scalars.Arithmetic},
	{"SwapMerge", scalars.SwapMerge},
	{"Nested", scalars.Nested},
	{"Predicate", scalars.Predicate},
	{"Flags", scalars.Flags},
	{"DivRem", scalars.DivRem},
	{"Ignored", scalars.Ignored},
	{"ShortCircuit", scalars.ShortCircuit},
}

type input struct {
	a, b   uint64
	choose bool
}

func bit(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

type outcome struct {
	value        uint64
	divideByZero bool
}

func (f fixture) native(i input) (want outcome) {
	defer func() {
		if p := recover(); p != nil {
			e, ok := p.(runtime.Error)
			if !ok || e.Error() != "runtime error: integer divide by zero" {
				panic(p)
			}
			want = outcome{divideByZero: true}
		}
	}()
	switch fn := f.fn.(type) {
	case func(uint64, uint64, bool) uint64:
		want.value = fn(i.a, i.b, i.choose)
	case func(uint64, uint64, bool) bool:
		want.value = bit(fn(i.a, i.b, i.choose))
	default:
		panic("unsupported fixture signature")
	}
	return want
}

func (f fixture) load(t *testing.T) *ir.Program {
	t.Helper()
	p, err := frontend.Load(".", "./testdata/scalars", f.name)
	if err != nil {
		t.Fatal(err)
	}
	if err := ir.Validate(p); err != nil {
		t.Fatal(err)
	}
	_, flag := f.fn.(func(uint64, uint64, bool) bool)
	if (flag && p.Result != "bool") || (!flag && p.Result != "uint64") {
		t.Fatalf("result type %s disagrees with %T", p.Result, f.fn)
	}
	return p
}

const max = ^uint64(0)

// Guard against losing test coverage as the Go SSA builder evolves.
func TestExtractedOperations(t *testing.T) {
	ops := map[string]bool{}
	multiPhi := false
	for _, f := range fixtures {
		p := f.load(t)
		for _, b := range p.Blocks {
			if len(b.Params) >= 2 {
				multiPhi = true
			}
			for _, op := range b.Ops {
				ops[op.Kind] = true
			}
		}
	}
	if !multiPhi {
		t.Error("missing a multi-parameter join in the extracted fixtures")
	}
	for _, kind := range []string{"const", "+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "!"} {
		if !ops[kind] {
			t.Errorf("fixture set did not emit %q", kind)
		}
	}
}

func TestEvaluator(t *testing.T) {
	for _, f := range fixtures {
		t.Run(f.name, func(t *testing.T) {
			p := f.load(t)
			check := func(i input) {
				want := f.native(i)
				got, err := ir.Eval(p, []uint64{i.a, i.b, bit(i.choose)})
				if want.divideByZero {
					if !errors.Is(err, ir.ErrDivideByZero) {
						t.Fatalf("%+v: Go panicked on zero divisor, IR returned %d, %v", i, got, err)
					}
				} else if err != nil || got != want.value {
					t.Fatalf("%+v: Go returned %d, IR returned %d, %v", i, want.value, got, err)
				}
			}
			boundaries := []uint64{0, 1, 2, 3, 4, 6, 7, 8, 41, 42, 43, 1 << 32, 1<<63 - 1, 1 << 63, max - 1, max}
			for _, a := range boundaries {
				for _, b := range boundaries {
					check(input{a, b, false})
					check(input{a, b, true})
				}
			}
			rng := rand.New(rand.NewPCG(2026, 12))
			for range 512 {
				check(input{rng.Uint64(), rng.Uint64(), rng.IntN(2) == 1})
			}
		})
	}
}

func TestLean(t *testing.T) {
	bin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean executable required for generated examples")
	}
	// Keep generated examples small, but include both paths at b=0 and
	// asymmetric operands that expose overwriting one phi before the next.
	inputs := []input{
		{0, 0, false}, {7, 0, true}, {7, 0, false}, {1, 2, true}, {2, 1, true}, {3, 3, true},
		{42, 3, false}, {41, 42, true}, {max, 1, true}, {0, max, false}, {1 << 63, 3, true},
	}
	for _, f := range fixtures {
		t.Run(f.name, func(t *testing.T) {
			p := f.load(t)
			src, err := lean.Render(p)
			if err != nil {
				t.Fatal(err)
			}
			buf := bytes.NewBufferString(src + "\n")
			for _, i := range inputs {
				want := f.native(i)
				rhs := fmt.Sprintf(".number %d", want.value)
				if want.divideByZero {
					rhs = ".divideByZero"
				} else if p.Result == "bool" {
					rhs = fmt.Sprintf(".flag %t", want.value == 1)
				}
				fmt.Fprintf(buf, "example : implementation %d %d %d = %s := by decide\n", i.a, i.b, bit(i.choose), rhs)
			}
			path := filepath.Join(t.TempDir(), f.name+".lean")
			if err := os.WriteFile(path, buf.Bytes(), 0600); err != nil {
				t.Fatal(err)
			}
			ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
			defer cancel()
			if out, err := exec.CommandContext(ctx, bin, path).CombinedOutput(); err != nil {
				t.Fatalf("Lean check: %v\n%s\n%s", err, out, buf)
			}
		})
	}
}
