package core_test

import (
	"errors"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/looporacle"
)

// Count actual header visits, including the failing condition on normal exit.
// Losing a transition or charging fuel for a skipped branch changes the
// smallest budget that succeeds, even if the returned values still agree.
func checkLoopBudget(t *testing.T, p *core.Program, visits int, args []core.Value, want ...uint64) {
	t.Helper()
	if visits > 0 {
		if got, err := core.EvalFuel(p, args, visits-1); got != nil || !errors.Is(err, core.ErrFuel) {
			t.Fatalf("%s%v with %d visits: got %v, %v, want exhaustion", p.Function, args, visits-1, got, err)
		}
	}
	for _, budget := range []int{visits, visits + 1} {
		if got, err := core.EvalFuel(p, args, budget); err != nil || !reflect.DeepEqual(got, fields(want...).Fields) {
			t.Fatalf("%s%v with %d visits: got %v, %v, want %v", p.Function, args, budget, got, err, want)
		}
	}
}

func TestGeneralLoopOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	// The host executes the native functions. Loop counts fit either int
	// width and every other scalar is fixed-width, so the oracle is portable.
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			ps, err := core.LoadRoots("./testdata/looporacle", ".", []string{"Five", "Cube", "Rotate", "Fork", "Prefix"})
			if err != nil {
				t.Fatal(err)
			}
			for _, p := range ps {
				if p.Bits != bits {
					t.Fatalf("%s: got %d-bit IR, want %d", p.Function, p.Bits, bits)
				}
			}
			five, cube, rotate, fork, prefix := ps[0], ps[1], ps[2], ps[3], ps[4]
			for n := -1; n <= 6; n++ {
				i := uint64(n)
				count := max(n, 0)
				a, b, flag := looporacle.Five(n, 253)
				checkLoopBudget(t, five, 5*(count+1), fields(i, 253).Fields, uint64(a), uint64(b), bitWord(flag))

				const seed = 0xfffffffd
				sum := looporacle.Cube(n, seed)
				visits := (count + 1) * (1 + count + count*count)
				checkLoopBudget(t, cube, visits, fields(i, seed).Fields, uint64(sum))
				if n == 6 {
					// 301 visits exceed Eval's default 256. A larger explicit
					// budget just succeeded on this same terminating input.
					checkEval(t, cube, fields(i, seed).Fields, core.ErrFuel)
				}

				x, y, z := looporacle.Rotate(n, 127, -128, 3)
				checkLoopBudget(t, rotate, count+1, fields(i, 127, ^uint64(127), 3).Fields, uint64(x), uint64(y), uint64(z))
				for _, left := range []bool{false, true} {
					value := looporacle.Fork(n, left, 65535)
					checkLoopBudget(t, fork, 2*(n+1), fields(i, bitWord(left), 65535).Fields, uint64(value))
				}
			}

			xs := []uint64{1, 7, 1 << 63, 9, ^uint64(0)}
			for n := 0; n <= len(xs); n++ {
				visits := n + 1 + n*(n+1)/2
				args := []core.Value{{Slice: xs}, {Word: uint64(n)}}
				checkLoopBudget(t, prefix, visits, args, looporacle.Prefix(xs, n))
				// Truncate the input just before the last load. The preceding
				// prefix's exit test now tries to load the first missing element.
				args[0].Slice = xs[:n]
				args[1].Word++
				if _, err := core.EvalFuel(prefix, args, visits-1); !errors.Is(err, core.ErrFuel) {
					t.Fatalf("prefix %d before load: %v", n, err)
				}
				if _, err := core.EvalFuel(prefix, args, visits); !errors.Is(err, core.ErrInvalid) {
					t.Fatalf("prefix %d at load: %v", n, err)
				}
			}
		})
	}
}
