package leanengine

import (
	"fmt"
	"math"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/logic"
)

// Use ordinary compiled Go operations as the oracle for both Eval and
// the proposition sent to Lean. Exercise counts wider than the value.
func TestWordSemantics(t *testing.T) {
	var claims []string
	literal := func(sort logic.Sort, v uint64) logic.Node { return logic.Node{Op: logic.Const, Sort: sort, Value: v} }
	probe := func(op logic.Op, want logic.Node, inputs ...logic.Node) {
		t.Helper()
		n := logic.Node{Op: op, Sort: want.Sort}
		for i := range inputs {
			n.Args = append(n.Args, uint32(i))
		}
		k := uint32(len(inputs))
		o, err := logic.New(logic.Spec{Width: 64, Nodes: append(inputs, n, want, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{k, k + 1}}), Conclusion: k + 2})
		if err != nil {
			t.Fatal(op, err)
		}
		if ok, err := o.Eval(nil); err != nil || !ok {
			t.Fatalf("operation %d: %+v, %v", op, o.Spec(), err)
		}
		target, _, err := renderTarget(o.Spec())
		if err != nil {
			t.Fatal(err)
		}
		claims = append(claims, target)
	}
	i16 := func(x int16) logic.Node { return literal(logic.I16, uint64(uint16(x))) }
	u32 := func(x uint32) logic.Node { return literal(logic.BV32, uint64(x)) }
	boolean := func(x bool) logic.Node {
		if x {
			return literal(logic.Bool, 1)
		}
		return literal(logic.Bool, 0)
	}
	x, y := int16(-30000), int16(3)
	probe(logic.Mul, i16(x*y), i16(x), i16(y))
	probe(logic.Lt, boolean(x < y), i16(x), i16(y))
	probe(logic.Le, boolean(y <= x), i16(y), i16(x))
	probe(logic.BitClear, i16(y&^x), i16(y), i16(x))
	probe(logic.BitAnd, i16(x&y), i16(x), i16(y))
	probe(logic.BitOr, i16(x|y), i16(x), i16(y))
	probe(logic.BitXor, i16(x^y), i16(x), i16(y))
	probe(logic.BitNot, i16(^x), i16(x))
	probe(logic.Convert, u32(uint32(x)), i16(x))
	probe(logic.Convert, literal(logic.I8, uint64(uint8(x))), i16(x))
	probe(logic.Convert, literal(logic.I64, math.MaxUint32), u32(math.MaxUint32))
	probe(logic.Convert, literal(logic.I32, math.MaxUint16), literal(logic.BV16, math.MaxUint16))
	probe(logic.And, boolean(false), boolean(true), boolean(false))
	probe(logic.Or, boolean(true), boolean(false), boolean(true))
	for _, s := range []uint64{0, 1, 15, 16, 32, math.MaxUint64} {
		count := literal(logic.BV64, s)
		probe(logic.Shl, i16(x<<s), i16(x), count)
		probe(logic.Shr, i16(x>>s), i16(x), count)
		probe(logic.Shr, u32(uint32(x)>>s), u32(uint32(x)), count)
	}
	if _, err := exec.LookPath(lean.Command()); err != nil {
		t.Log("Go checks only, Lean unavailable")
		return
	}
	src := fmt.Sprintf("theorem checked : %s := by decide\n#print axioms checked\n", strings.Join(claims, " ∧ "))
	if _, out, err := check.Run(src); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
