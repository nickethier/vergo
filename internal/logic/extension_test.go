package logic

import (
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"testing"
)

func TestVersionSelection(t *testing.T) {
	// x <= -2 for signed 16-bit x on a 32-bit target.
	wire, err := hex.DecodeString("766572676f2e6f626c69676174696f6e00" +
		"000000020000000220" + "0000000107" + "00000003" +
		"010700000000" + "0207fffe" + "06010000000000000001" +
		"000000000000000200000000")
	if err != nil {
		t.Fatal(err)
	}
	o, err := Decode(wire)
	if err != nil {
		t.Fatal(err)
	}
	for x := range uint64(1 << 16) {
		if ok, err := o.Eval([]uint64{x}); err != nil || ok != (int16(x) <= -2) {
			t.Fatalf("signed comparison %d: %v %v", x, ok, err)
		}
	}
	if _, err := o.Eval([]uint64{1 << 16}); err == nil {
		t.Fatal("accepted oversized input")
	}
	for i := range wire {
		if _, err := Decode(wire[:i]); err == nil {
			t.Fatalf("truncation %d", i)
		}
	}
	for _, tc := range []struct {
		data  []byte
		wrong uint32
	}{{wire, 1}, {overflowWire(), 2}} {
		for mask := 1; mask <= 3; mask++ {
			bad := bytes.Clone(tc.data)
			if mask&1 != 0 {
				binary.BigEndian.PutUint32(bad[len(domain):], tc.wrong)
			}
			if mask&2 != 0 {
				binary.BigEndian.PutUint32(bad[len(domain)+4:], tc.wrong)
			}
			if _, err := Decode(bad); err == nil {
				t.Fatal("accepted wrong version")
			}
		}
	}
	s := Spec{Width: 64, Nodes: []Node{{Op: Const, Sort: Bool}}}
	original, err := New(s)
	if err != nil {
		t.Fatal(err)
	}
	s.Nodes = append(s.Nodes, Node{Op: Const, Sort: I64})
	dead, err := New(s)
	if err != nil || dead.ID() != original.ID() {
		t.Fatal("dead node changed identity")
	}
	s.Inputs = []Sort{I64}
	unused, err := New(s)
	if err != nil || binary.BigEndian.Uint32(unused.Bytes()[len(domain):]) != 2 {
		t.Fatal("ignored unused input")
	}
}

func TestExtendedValidation(t *testing.T) {
	for _, bad := range []Node{
		{Op: Const, Sort: I8, Value: 256},
		{Op: Const, Sort: BV32, Value: 1 << 32},
		{Op: Convert, Sort: Bool, Args: []uint32{1}},
		{Op: Convert, Sort: I32, Args: []uint32{0}},
		{Op: Shl, Sort: BV8, Args: []uint32{1, 2}},
		{Op: Shr, Sort: BV8, Args: []uint32{2, 1}},
		{Op: BitNot, Sort: Bool, Args: []uint32{0}},
		{Op: And, Sort: Bool, Args: []uint32{0, 1}},
		{Op: Mul, Sort: I8, Args: []uint32{2, 1}},
	} {
		if _, err := New(Spec{Width: 32, Nodes: []Node{{Op: Const, Sort: Bool}, {Op: Const, Sort: BV8}, {Op: Const, Sort: I8}, bad}}); err == nil {
			t.Fatalf("accepted %+v", bad)
		}
	}
}

func TestExtendedBooleans(t *testing.T) {
	for _, op := range []Op{And, Or} {
		o, err := New(Spec{Width: 64, Inputs: []Sort{Bool, Bool}, Nodes: []Node{
			{Op: Arg, Sort: Bool}, {Op: Arg, Sort: Bool, Value: 1}, {Op: op, Sort: Bool, Args: []uint32{0, 1}},
		}, Conclusion: 2})
		if err != nil {
			t.Fatal(err)
		}
		if binary.BigEndian.Uint32(o.Bytes()[len(domain):]) != 2 {
			t.Fatal("ignored new operation")
		}
		o, err = Decode(o.Bytes())
		if err != nil {
			t.Fatal(err)
		}
		for x := range uint64(2) {
			for y := range uint64(2) {
				want := x == 1 && y == 1
				if op == Or {
					want = x == 1 || y == 1
				}
				if ok, err := o.Eval([]uint64{x, y}); err != nil || ok != want {
					t.Fatalf("op %d on %v %v: %v %v", op, x, y, ok, err)
				}
			}
		}
	}
}
