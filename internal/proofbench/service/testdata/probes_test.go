// Compiled with the two reviewed shop files in an isolated test module.
// Emit only decimal words, byte lists and Booleans into Lean examples.
package shop

import (
	"fmt"
	"math"
	"os"
	"slices"
	"strings"
	"testing"
)

func TestProbes(t *testing.T) {
	var out strings.Builder
	emit := func(rule bool, format string, args ...any) {
		if !rule {
			t.Fatalf("shop rule failed: "+format, args...)
		}
		fmt.Fprintf(&out, "example : "+format+" := by decide\n", args...)
	}
	const min, max = math.MinInt64, math.MaxInt64
	words := []int64{min, min + 1, -2, -1, 0, 1, 2, max - 1, max}
	var counterexample bool
	switch os.Getenv("PROBE") {
	case "State":
		for _, x := range words {
			s := State(x)
			ok := RuleClosedNotEditable(s)
			emit(ok, "stateProbe %d = (%t, %t)", uint64(x), s.CanEdit(), ok)
			// False strengthening: Closed can be edited.
			counterexample = counterexample || s == Closed && !s.CanEdit()
		}
	case "Withdraw":
		for _, b := range words {
			for _, n := range words {
				a, other := Account{b}, Account{b}
				alias := &a
				err := a.Withdraw(n)
				if alias.Balance != a.Balance || other.Balance != b || (err != nil && a.Balance != b) {
					t.Fatal("withdraw frame violation", b, n)
				}
				ok := RuleWithdrawNeverNegative(b, n)
				emit(ok, "withdrawProbe %d %d = (%d, %t, %t)", uint64(b), uint64(n), uint64(alias.Balance), err == nil, ok)
				// A positive balance need not stay strictly positive.
				counterexample = counterexample || b == 1 && n == 1 && a.Balance == 0
			}
		}
	case "Sum":
		for _, v := range views([]uint64{9, math.MaxUint64, 1, 0, 9}) {
			before := slices.Clone(v.data)
			xs := v.slice()
			sum, ok := Sum(xs), RuleSumEmpty(xs)
			if !slices.Equal(before, v.data) {
				t.Fatal("sum changed backing storage")
			}
			emit(ok, "(%s).map sumProbe = some (%d, %t)", v.lean("BitVec 64", func(x uint64) string { return fmt.Sprint(x) }), sum, ok)
			// A nonempty slice can sum to zero by wraparound.
			counterexample = counterexample || len(xs) == 2 && xs[0] == math.MaxUint64 && sum == 0
		}
	case "Contains":
		for _, v := range views([]string{"outside", "", "a\x00", "\xff", "a\x00"}) {
			before := slices.Clone(v.data)
			xs := v.slice()
			for _, s := range []string{"outside", "", "a\x00", "\xff", "missing"} {
				found, ok := Contains(xs, s), RuleContainsFirst(xs)
				if !slices.Equal(before, v.data) {
					t.Fatal("contains changed backing storage")
				}
				emit(ok, "(%s).map (fun xs => containsProbe xs %s) = some (%t, %t)", v.lean("List UInt8", bytesOf), bytesOf(s), found, ok)
				// A present element need not be first.
				counterexample = counterexample || found && len(xs) > 0 && xs[0] != s
			}
		}
	default:
		t.Fatal("unknown probe")
	}
	if !counterexample {
		t.Fatal("missing negative control")
	}
	if err := os.WriteFile("examples.lean", []byte(out.String()), 0600); err != nil {
		t.Fatal(err)
	}
}

func bytesOf(s string) string {
	a := make([]string, len(s))
	for i, b := range []byte(s) {
		a[i] = fmt.Sprint(b)
	}
	return "[" + strings.Join(a, ",") + "]"
}

// Each non-nil view aliases the same array, including its hidden prefix and tail.
type view[T any] struct {
	data        []T
	lo, hi, end int
}

func views[T any](a []T) []view[T] {
	vs := []view[T]{{}, {data: []T{}}}
	for lo := 0; lo <= len(a); lo++ {
		for hi := lo; hi <= len(a); hi++ {
			vs = append(vs, view[T]{a, lo, hi, len(a)})
		}
	}
	return append(vs, view[T]{a, 1, 3, 3})
}
func (v view[T]) slice() []T { return v.data[v.lo:v.hi:v.end] }
func (v view[T]) lean(typ string, repr func(T) string) string {
	backing := "none"
	if v.data != nil {
		a := make([]string, len(v.data))
		for i, x := range v.data {
			a[i] = repr(x)
		}
		backing = "(some [" + strings.Join(a, ",") + "])"
	}
	return fmt.Sprintf("visible (α := %s) %s %d %d %d", typ, backing, v.lo, v.hi-v.lo, v.end-v.lo)
}
