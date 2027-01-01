package bitproof

import (
	"testing"

	"github.com/nickethier/vergo/internal/logic"
)

// Read a computed word at one assignment. This test oracle visits decision
// edges directly, independently of model generation and proof checking.
func (d *diagram) read(x word, values []uint64) uint64 {
	var assignment [maxInputs]bool
	for i, input := range d.inputs {
		for j, b := range input {
			assignment[d.nodes[b>>1].variable] = values[i]>>j&1 != 0
		}
	}
	var value uint64
	for i, b := range x {
		for b > 1 {
			n := d.nodes[b>>1]
			next := n.low
			if assignment[n.variable] {
				next = n.high
			}
			b = next ^ (b & 1)
		}
		value |= uint64(b) << i
	}
	return value
}

func TestBytePairs(t *testing.T) {
	boolWord := func(b bool) uint64 {
		if b {
			return 1
		}
		return 0
	}
	for _, tc := range []struct {
		op             logic.Op
		source, result logic.Sort
		expected       func(uint8, uint8) uint64
	}{
		{logic.Add, logic.BV8, logic.BV8, func(x, y uint8) uint64 { return uint64(x + y) }},
		{logic.Sub, logic.I8, logic.I8, func(x, y uint8) uint64 { return uint64(uint8(int8(x) - int8(y))) }},
		{logic.Mul, logic.BV8, logic.BV8, func(x, y uint8) uint64 { return uint64(x * y) }},
		{logic.Eq, logic.BV8, logic.Bool, func(x, y uint8) uint64 { return boolWord(x == y) }},
		{logic.Le, logic.BV8, logic.Bool, func(x, y uint8) uint64 { return boolWord(x <= y) }},
		{logic.Lt, logic.BV8, logic.Bool, func(x, y uint8) uint64 { return boolWord(x < y) }},
		{logic.Le, logic.I8, logic.Bool, func(x, y uint8) uint64 { return boolWord(int8(x) <= int8(y)) }},
		{logic.Lt, logic.I8, logic.Bool, func(x, y uint8) uint64 { return boolWord(int8(x) < int8(y)) }},
		{logic.BitAnd, logic.BV8, logic.BV8, func(x, y uint8) uint64 { return uint64(x & y) }},
		{logic.BitOr, logic.BV8, logic.BV8, func(x, y uint8) uint64 { return uint64(x | y) }},
		{logic.BitXor, logic.BV8, logic.BV8, func(x, y uint8) uint64 { return uint64(x ^ y) }},
		{logic.BitClear, logic.BV8, logic.BV8, func(x, y uint8) uint64 { return uint64(x &^ y) }},
		{logic.BitNot, logic.BV8, logic.BV8, func(x, y uint8) uint64 { return uint64(^x) }},
		{logic.Shl, logic.BV8, logic.BV8, func(x, y uint8) uint64 { return uint64(x << y) }},
		{logic.Shr, logic.BV8, logic.BV8, func(x, y uint8) uint64 { return uint64(x >> y) }},
		{logic.Shr, logic.I8, logic.I8, func(x, y uint8) uint64 { return uint64(uint8(int8(x) >> y)) }},
		{logic.Convert, logic.I8, logic.I64, func(x, y uint8) uint64 { return uint64(int8(x)) }},
		{logic.Convert, logic.BV8, logic.I16, func(x, y uint8) uint64 { return uint64(x) }},
	} {
		d, err := newDiagram(logic.Spec{Inputs: []logic.Sort{tc.source, logic.BV8}, Nodes: []logic.Node{{}}})
		if err != nil {
			t.Fatal(err)
		}
		w := &work{ctx: t.Context(), remaining: maxGates}
		s := solver{diagram: d, work: w, memo: make(map[pair]edge)}
		out := (circuit{w, s.solve}).op(logic.Node{Op: tc.op, Sort: tc.result}, tc.source, d.inputs[0], d.inputs[1], nil)
		if s.err != nil {
			t.Fatalf("%d: %v", tc.op, s.err)
		}
		for x := range uint64(256) {
			for y := range uint64(256) {
				got := d.read(out, []uint64{x, y})
				if want := tc.expected(uint8(x), uint8(y)); got != want {
					t.Fatalf("op=%d sort=%d (%d,%d): got %d want %d", tc.op, tc.source, x, y, got, want)
				}
			}
		}
	}
}

func TestBranchAndWideShift(t *testing.T) {
	// If x is nonnegative then its arithmetic right shift by a huge count
	// is zero. Otherwise every output bit is one.
	o := goal(t, logic.Spec{Width: 64, Inputs: []logic.Sort{logic.I64}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.I64},
		{Op: logic.Const, Sort: logic.I64},
		{Op: logic.Const, Sort: logic.I64, Value: ^uint64(0)},
		{Op: logic.Const, Sort: logic.BV64, Value: ^uint64(0)},
		{Op: logic.Shr, Sort: logic.I64, Args: []uint32{0, 3}},
		{Op: logic.Lt, Sort: logic.Bool, Args: []uint32{0, 1}},
		{Op: logic.Ite, Sort: logic.I64, Args: []uint32{5, 2, 1}},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{4, 6}},
	}, Conclusion: 7})
	prove(t, o)
}

// De Morgan exercises both Boolean lowering and complemented edges.
func TestBoolean(t *testing.T) {
	o := goal(t, logic.Spec{Width: 32, Inputs: []logic.Sort{logic.Bool, logic.Bool}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.Bool}, {Op: logic.Arg, Sort: logic.Bool, Value: 1},
		{Op: logic.Not, Sort: logic.Bool, Args: []uint32{0}},
		{Op: logic.Not, Sort: logic.Bool, Args: []uint32{1}},
		{Op: logic.Or, Sort: logic.Bool, Args: []uint32{2, 3}},
		{Op: logic.And, Sort: logic.Bool, Args: []uint32{0, 1}},
		{Op: logic.Not, Sort: logic.Bool, Args: []uint32{5}},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{4, 6}},
	}, Conclusion: 7})
	prove(t, o)
}
