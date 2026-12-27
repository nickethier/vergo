package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// Compiled Go panics for a negative count, also if the count has no type.
func TestUntypedShiftCounts(t *testing.T) {
	enterProbeModule(t, `package probe

func Right(x uint) int          { return 1 << (-7 >> x) }
func Left(x uint) int           { return 1 << (1 << x) }
func Sum(x uint) int            { return 1 >> (3 - 1<<x) }
func Dropped(x uint) int        { _ = 1 << (-7 >> x); return 0 }
func Assigned(n int, x uint) int { n <<= -7 >> x; return n }
func Loop(xs []uint) (n int) {
	for _, x := range xs {
		n += 1 << (-7 >> x)
	}
	return n
}
func Calls(x uint) int      { return Right(x) }
func RuleRight(x uint) bool { return Right(x) == 0 }

func Typed(x uint) int      { return 1 << (int(-7) >> x) }
func Variable(x uint) int   { n := -7 >> x; return 1 << n }
func Unsigned(x uint) int   { return 1 << (x >> 2) }
func Constant(x int) int    { return x << (1 << 3) }
func Mixed(x, y int) int    { return y << (x - 1<<2) }
`)
	for _, name := range []string{"Right", "Left", "Sum", "Dropped", "Assigned", "Loop", "Calls", "RuleRight"} {
		if _, err := core.Load(".", ".", name); err == nil || !strings.Contains(err.Error(), "computed from constants without a type") {
			t.Errorf("%s: got %v", name, err)
		}
	}
	for _, name := range []string{"Typed", "Variable", "Unsigned", "Constant", "Mixed"} {
		if _, err := core.Load(".", ".", name); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
	p, err := core.Load(".", ".", "Typed")
	if err != nil {
		t.Fatal(err)
	}
	if o, err := core.Execute(p, []core.Value{{Word: 1}}); err != nil || o.Cause != core.ErrNegativeShift {
		t.Errorf("got %v, %v", o, err)
	}
}
