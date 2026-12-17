package core_test

import (
	"errors"
	"fmt"
	"math"
	"math/rand/v2"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/examples/search"
	"github.com/nickethier/vergo/examples/sum"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/bytecases"
	"github.com/nickethier/vergo/internal/core/testdata/scalars"
	fixtures "github.com/nickethier/vergo/internal/core/testdata/search"
)

func loadLegacy(t *testing.T, pkg, name string) *core.Program {
	t.Helper()
	p, err := core.Load(".", pkg, name)
	if err != nil {
		t.Fatal(err)
	}
	if err := core.Validate(p); err != nil {
		t.Fatal(err)
	}
	return p
}

func oneResult(t *testing.T, p *core.Program, args ...core.Value) (uint64, error) {
	t.Helper()
	values, err := core.Eval(p, args)
	if err != nil {
		return 0, err
	}
	if len(values) != 1 {
		t.Fatalf("%s returned %v, expected a single value", p.Function, values)
	}
	return values[0].Word, nil
}

func flagWord(v bool) uint64 {
	if v {
		return 1
	}
	return 0
}

// Native code supplies the expected result or the precise arithmetic failure.
func scalarOracle(fn any, a, b uint64, choose bool) (value uint64, zero bool) {
	defer func() {
		if p := recover(); p != nil {
			if e, ok := p.(runtime.Error); !ok || e.Error() != "runtime error: integer divide by zero" {
				panic(p)
			}
			zero = true
		}
	}()
	switch f := fn.(type) {
	case func(uint64, uint64, bool) uint64:
		return f(a, b, choose), false
	case func(uint64, uint64, bool) bool:
		return flagWord(f(a, b, choose)), false
	default:
		panic("unknown scalar signature")
	}
}

// Record the reachable operation vocabulary so a compiler change that drops a
// short-circuit branch or replaces an edge with a constant is visible.
func recordScalarOps(ops map[string]bool, n *core.Node) {
	if n == nil {
		return
	}
	var walk func(*core.Expr)
	walk = func(e *core.Expr) {
		if e == nil {
			return
		}
		ops[e.Op] = true
		for _, arg := range e.Args {
			walk(arg)
		}
	}
	walk(n.Cond)
	for _, check := range n.Checks {
		walk(check)
	}
	for _, value := range n.Values {
		walk(value)
	}
	recordScalarOps(ops, n.Yes)
	recordScalarOps(ops, n.No)
}

func TestLegacyScalars(t *testing.T) {
	ops := make(map[string]bool)
	for _, tc := range []struct {
		name string
		fn   any
	}{
		{"Arithmetic", scalars.Arithmetic}, {"SwapMerge", scalars.SwapMerge}, {"Nested", scalars.Nested},
		{"Predicate", scalars.Predicate}, {"Flags", scalars.Flags}, {"DivRem", scalars.DivRem},
		{"Ignored", scalars.Ignored}, {"ShortCircuit", scalars.ShortCircuit},
	} {
		p := loadLegacy(t, "./testdata/scalars", tc.name)
		recordScalarOps(ops, p.Entry)
		t.Run(tc.name, func(t *testing.T) {
			_, flag := tc.fn.(func(uint64, uint64, bool) bool)
			if len(p.Results) != 1 || flag && p.Results[0] != "bool" || !flag && p.Results[0] != "uint64" {
				t.Fatalf("incorrect result type %v for %T", p.Results, tc.fn)
			}
			check := func(a, b uint64, choose bool) {
				want, zero := scalarOracle(tc.fn, a, b, choose)
				got, err := oneResult(t, p, core.Value{Word: a}, core.Value{Word: b}, core.Value{Word: flagWord(choose)})
				if zero {
					if !errors.Is(err, core.ErrDivideByZero) {
						t.Fatalf("(%d,%d,%t) native divide by zero, IR %d %v", a, b, choose, got, err)
					}
				} else if err != nil || got != want {
					t.Fatalf("(%d,%d,%t) native %d, IR %d %v", a, b, choose, want, got, err)
				}
			}
			boundaries := []uint64{0, 1, 2, 3, 4, 6, 7, 8, 41, 42, 43, 1 << 32, 1<<63 - 1, 1 << 63, math.MaxUint64 - 1, math.MaxUint64}
			for _, a := range boundaries {
				for _, b := range boundaries {
					check(a, b, false)
					check(a, b, true)
				}
			}
			rng := rand.New(rand.NewPCG(2026, 12))
			for range 512 {
				check(rng.Uint64(), rng.Uint64(), rng.IntN(2) == 1)
			}
		})
	}
	t.Run("Operations", func(t *testing.T) {
		for _, op := range []string{"const", "+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "!"} {
			if !ops[op] {
				t.Errorf("missing operation %q in scalar corpus", op)
			}
		}
	})
}

func TestLegacyByteLoops(t *testing.T) {
	const pkg = "./testdata/bytecases"
	for _, tc := range []struct {
		pkg, name string
		slots     int
		native    func(uint8) uint8
	}{
		{"../../examples/sum", "Sum8", 2, sum.Sum8},
		{pkg, "Countdown", 1, bytecases.Countdown},
		{pkg, "Fibonacci", 3, bytecases.Fibonacci},
		{pkg, "Branch", 2, bytecases.Branch},
		{pkg, "DropLast", 2, bytecases.DropLast},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := loadLegacy(t, tc.pkg, tc.name)
			if len(p.Slots) != tc.slots {
				t.Fatalf("slots %v, expected %d", p.Slots, tc.slots)
			}
			for n := range 256 {
				got, err := oneResult(t, p, core.Value{Word: uint64(n)})
				if want := tc.native(uint8(n)); err != nil || got != uint64(want) {
					t.Fatalf("input %d: native %d, IR %d %v", n, want, got, err)
				}
			}
		})
	}
	if sum.Sum8(2) != 1 || bytecases.DropLast(2) != 0 {
		t.Fatal("missing last-addition control")
	}
	// The exit test takes a visit of its own.
	p := loadLegacy(t, "../../examples/sum", "Sum8")
	for n := range 256 {
		in := []core.Value{{Word: uint64(n)}}
		if _, err := core.EvalFuel(p, in, n); !errors.Is(err, core.ErrFuel) {
			t.Fatalf("Sum8(%d), budget %d: expected exhaustion, got %v", n, n, err)
		}
		if got, err := core.EvalFuel(p, in, n+1); err != nil || len(got) != 1 || got[0].Word != uint64(uint8(n*(n-1)/2)) {
			t.Fatalf("Sum8(%d), budget %d: %v %v", n, n+1, got, err)
		}
	}
	// The odd endpoint can never be reached. Never run this mutant natively.
	p = loadLegacy(t, pkg, "Stalled")
	if _, err := oneResult(t, p, core.Value{Word: 255}); !errors.Is(err, core.ErrFuel) {
		t.Fatalf("Stalled(255): %v", err)
	}
	if got, err := oneResult(t, p, core.Value{Word: 254}); err != nil || got != 254 {
		t.Fatalf("Stalled(254): %d %v", got, err)
	}
}

func searchOracle(f func([]uint64, uint64) int, xs []uint64, key uint64) (value int, invalid bool) {
	defer func() {
		if p := recover(); p != nil {
			if e, ok := p.(runtime.Error); !ok || !strings.Contains(e.Error(), "index out of range") {
				panic(p)
			}
			invalid = true
		}
	}()
	return f(xs, key), false
}

func TestLegacySearch(t *testing.T) {
	const pkg = "./testdata/search"
	for _, tc := range []struct {
		pkg, name string
		native    func([]uint64, uint64) int
	}{
		{"../../examples/search", "LowerBound", search.LowerBound},
		{"../../examples/search", "LowerBoundHelper", search.LowerBoundHelper},
		{pkg, "Third", fixtures.Third},
		{pkg, "UpperBound", fixtures.UpperBound},
		{pkg, "PastEnd", fixtures.PastEnd},
		{pkg, "BeforeStart", fixtures.BeforeStart},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := loadLegacy(t, tc.pkg, tc.name)
			check := func(xs []uint64, key uint64) {
				want, invalid := searchOracle(tc.native, xs, key)
				got, err := oneResult(t, p, core.Value{Slice: xs}, core.Value{Word: key})
				if invalid {
					if !errors.Is(err, core.ErrInvalid) {
						t.Fatalf("%v key=%d native bounds panic, IR %d %v", xs, key, got, err)
					}
				} else if err != nil || got != uint64(want) {
					t.Fatalf("%v key=%d native %d, IR %d %v", xs, key, want, got, err)
				}
			}
			for _, v := range []struct {
				xs  []uint64
				key uint64
			}{
				{nil, 0}, {[]uint64{}, 1}, {[]uint64{1}, 0}, {[]uint64{1}, 1}, {[]uint64{1}, 2},
				{[]uint64{1, 3, 3, 9}, 3}, {[]uint64{1, 3, 3, 9}, 7}, {[]uint64{9, 2, 5, 1}, 4},
				{[]uint64{0, 1 << 63, math.MaxUint64}, math.MaxUint64}, {[]uint64{0, 1 << 63, math.MaxUint64}, 1 << 63},
			} {
				check(v.xs, v.key)
			}
			// Include unsorted inputs to check execution beyond the theorem's domain.
			var visit func([]uint64)
			visit = func(xs []uint64) {
				for _, key := range []uint64{0, 1, 2, 1 << 63, math.MaxUint64} {
					check(xs, key)
				}
				if len(xs) < 4 {
					for _, v := range []uint64{0, 1, math.MaxUint64} {
						visit(append(xs, v))
					}
				}
			}
			visit(nil)
		})
	}
	xs := []uint64{1, 3, 3, 9}
	if search.LowerBound(xs, 3) != 1 || fixtures.UpperBound(xs, 3) != 3 {
		t.Fatal("lost tie mutant")
	}
	p := loadLegacy(t, pkg, "Stalled")
	if _, err := oneResult(t, p, core.Value{Slice: []uint64{1}}, core.Value{Word: 2}); !errors.Is(err, core.ErrFuel) {
		t.Fatalf("expected stalled search, got %v", err)
	}
	if got, err := oneResult(t, p, core.Value{Slice: []uint64{1}}, core.Value{Word: 1}); err != nil || got != 0 {
		t.Fatalf("terminating input returned %d %v", got, err)
	}
	// Constant division by two is safe in the writable loop. Never
	// discard the post-state by accepting a read-only search contract.
	writer := loadLegacy(t, pkg, "Writes")
	if !writer.Writable {
		t.Fatal("missing write effect")
	}
	if _, err := core.Render(writer, "lower-bound"); err == nil {
		t.Fatal("accepted mutation under read-only search contract")
	}
	restored, model := replayModel(t, writer)
	before := []uint64{1, 3, 5}
	after := slices.Clone(before)
	index := fixtures.Writes(after, 7)
	for _, q := range []*core.Program{writer, restored} {
		out, err := core.ExecuteFuel(q, []core.Value{{Slice: slices.Clone(before)}, {Word: 7}}, 4)
		if err != nil || out.Status != core.Returned || len(out.Results) != 1 || out.Results[0].Word != uint64(index) || len(out.PostState) != 1 || !slices.Equal(out.PostState[0].Slice, after) {
			t.Fatalf("Writes: %+v %v, want %d %v", out, err, index, after)
		}
	}
	var probes strings.Builder
	oracleExample(&probes, "[1,3,5] 7 4", fmt.Sprintf(".done %d %s", index, insertionList(after)))
	checkOracleLean(t, model, probes.String())
	// An ignored result still evaluates the read or divisor.
	for name, want := range map[string]error{"Ignored": core.ErrInvalid, "VariableDivisor": core.ErrDivideByZero} {
		p := loadLegacy(t, pkg, name)
		if _, err := oneResult(t, p, core.Value{Slice: []uint64{1}}, core.Value{Word: 2}); !errors.Is(err, want) {
			t.Fatalf("%s: expected %v, got %v", name, want, err)
		}
	}
}
