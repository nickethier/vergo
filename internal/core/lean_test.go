package core_test

import (
	"errors"
	"fmt"
	"math"
	"os/exec"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/examples/search"
	"github.com/nickethier/vergo/examples/sum"
	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/bytecases"
	"github.com/nickethier/vergo/internal/core/testdata/scalars"
	fixtures "github.com/nickethier/vergo/internal/core/testdata/search"
)

// Exercise the proof-facing definition against Go independently of Eval.
// The audit also checks the generated agreement theorem for each fixture.
func checkLeanCases(t *testing.T, pkg, name, kind, cases string) {
	t.Helper()
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean unavailable")
	}
	model, err := core.Render(loadLegacy(t, pkg, name), kind)
	if err != nil {
		t.Fatal(err)
	}
	const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
	if _, out, err := check.Run(model + "\n" + cases + audit); err != nil {
		t.Fatalf("%v\n%.1800s", err, out)
	}
}

func leanNumbers(xs []uint64) string {
	return strings.ReplaceAll(fmt.Sprint(xs), " ", ", ")
}

func TestLeanScalars(t *testing.T) {
	for _, tc := range []struct {
		name string
		fn   any
	}{
		{"Arithmetic", scalars.Arithmetic}, {"SwapMerge", scalars.SwapMerge}, {"Nested", scalars.Nested},
		{"Predicate", scalars.Predicate}, {"Flags", scalars.Flags}, {"DivRem", scalars.DivRem},
		{"Ignored", scalars.Ignored}, {"ShortCircuit", scalars.ShortCircuit},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var cases strings.Builder
			for _, i := range []struct {
				a, b   uint64
				choose bool
			}{
				{0, 0, false}, {7, 0, true}, {7, 0, false}, {1, 2, true}, {2, 1, true}, {3, 3, true},
				{42, 3, false}, {41, 42, true}, {math.MaxUint64, 1, true}, {0, math.MaxUint64, false}, {1 << 63, 3, true},
			} {
				word, zero := scalarOracle(tc.fn, i.a, i.b, i.choose)
				rhs := fmt.Sprintf(".number %d", word)
				if zero {
					rhs = ".divideByZero"
				} else if _, flag := tc.fn.(func(uint64, uint64, bool) bool); flag {
					rhs = fmt.Sprintf(".flag %t", word == 1)
				}
				fmt.Fprintf(&cases, "example : implementation %d %d %d = %s := by decide\n", i.a, i.b, flagWord(i.choose), rhs)
			}
			checkLeanCases(t, "./testdata/scalars", tc.name, "scalar", cases.String())
		})
	}
}

func TestLeanByteLoops(t *testing.T) {
	const pkg = "./testdata/bytecases"
	for _, tc := range []struct {
		pkg, name string
		native    func(uint8) uint8
	}{
		{"../../examples/sum", "Sum8", sum.Sum8},
		{pkg, "Countdown", bytecases.Countdown}, {pkg, "Fibonacci", bytecases.Fibonacci},
		{pkg, "Branch", bytecases.Branch}, {pkg, "DropLast", bytecases.DropLast}, {pkg, "Stalled", nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			want := make([]string, 256)
			for n := range want {
				if tc.native != nil {
					want[n] = fmt.Sprintf("some %d", tc.native(uint8(n)))
				} else if n == 255 {
					// Stalled increments by two, wrapping before it can reach 255.
					want[n] = "none"
				} else {
					want[n] = fmt.Sprintf("some %d", (n+1)&^1)
				}
			}
			// Use the evaluator to share intermediate results. Kernel reduction of
			// both operands on each Fibonacci iteration would take exponential time.
			cases := fmt.Sprintf(`
#eval show IO Unit from do
  let want : List (Option Nat) := [%s]
  for i in [:256], expected in want do
    unless implementation i == expected do
      throw (IO.userError s!"byte mismatch at {i}")
`, strings.Join(want, ", "))
			checkLeanCases(t, tc.pkg, tc.name, "byte-loop", cases)
		})
	}
}

func TestLeanSearch(t *testing.T) {
	const pkg = "./testdata/search"
	for _, tc := range []struct {
		pkg, name string
		native    func([]uint64, uint64) int
	}{
		{"../../examples/search", "LowerBound", search.LowerBound},
		{"../../examples/search", "LowerBoundHelper", search.LowerBoundHelper},
		{pkg, "Third", fixtures.Third}, {pkg, "UpperBound", fixtures.UpperBound},
		{pkg, "PastEnd", fixtures.PastEnd}, {pkg, "BeforeStart", fixtures.BeforeStart},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var cases strings.Builder
			for _, i := range []struct {
				xs  []uint64
				key uint64
			}{
				{nil, 0}, {[]uint64{}, 1}, {[]uint64{1}, 0}, {[]uint64{1}, 1}, {[]uint64{1}, 2},
				{[]uint64{1, 3, 3, 9}, 3}, {[]uint64{1, 3, 3, 9}, 7}, {[]uint64{9, 2, 5, 1}, 4},
				{[]uint64{0, 1 << 63, math.MaxUint64}, math.MaxUint64}, {[]uint64{0, 1 << 63, math.MaxUint64}, 1 << 63},
			} {
				value, invalid := searchOracle(tc.native, i.xs, i.key)
				rhs := fmt.Sprintf("some %d", value)
				if invalid {
					rhs = "none"
				}
				fmt.Fprintf(&cases, "example : implementation %s %d = %s := by decide\n", leanNumbers(i.xs), i.key, rhs)
			}
			checkLeanCases(t, tc.pkg, tc.name, "lower-bound", cases.String())
		})
	}
	t.Run("Stalled", func(t *testing.T) {
		checkLeanCases(t, pkg, "Stalled", "lower-bound", `
example : implementation [1] 2 = none := by decide
example : implementation [1] 1 = some 0 := by decide
`)
	})
}

func TestLeanScans(t *testing.T) {
	backing := []uint64{2, 2, 2, 1, 2}
	for _, name := range []string{"Equal", "Index", "Contains", "Min", "Max"} {
		t.Run(name, func(t *testing.T) {
			var cases strings.Builder
			for _, i := range []struct {
				xs, ys []uint64
				key    uint64
			}{
				{nil, []uint64{}, 0}, {[]uint64{}, nil, 1}, {[]uint64{1}, nil, 0}, {[]uint64{1}, []uint64{1}, 1},
				{[]uint64{1, 3, 3, 9}, []uint64{1, 3, 3, 8}, 3}, {[]uint64{1, 3, 3, 9}, []uint64{1, 3, 3, 9}, 7},
				{[]uint64{9, 2, 5, 1}, []uint64{9, 2}, 4},
				{[]uint64{0, 1 << 63, math.MaxUint64}, []uint64{0, 1 << 63, math.MaxUint64}, math.MaxUint64},
				{[]uint64{0, 1 << 63, math.MaxUint64}, []uint64{math.MaxUint64, 1 << 63, 0}, 1 << 63},
				{[]uint64{math.MaxUint64}, []uint64{0}, math.MaxUint64},
				{backing[:2], backing[1:3], 2}, {backing[:3], backing[1:4], 1}, {backing, backing, 1},
			} {
				var rhs string
				switch name {
				case "Equal":
					rhs = fmt.Sprintf(".done %d", flagWord(slices.Equal(i.xs, i.ys)))
				case "Contains":
					rhs = fmt.Sprintf(".done %d", flagWord(slices.Contains(i.xs, i.key)))
				case "Index":
					rhs = fmt.Sprintf(".done (%d)", slices.Index(i.xs, i.key))
				case "Min", "Max":
					word, err := nativeExtreme(name, i.xs)
					if errors.Is(err, core.ErrPanic) {
						rhs = ".panic"
					} else if err != nil {
						t.Fatal(err)
					} else {
						rhs = fmt.Sprintf(".done %d", word)
					}
				}
				fmt.Fprintf(&cases, "example : implementation %s %s %d = %s := by decide\n", leanNumbers(i.xs), leanNumbers(i.ys), i.key, rhs)
			}
			checkLeanCases(t, "slices", name, strings.ToLower(name), cases.String())
		})
	}
}
