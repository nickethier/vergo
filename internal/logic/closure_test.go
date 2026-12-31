package logic

import (
	"bytes"
	"encoding/hex"
	"testing"
)

func TestClosure(t *testing.T) {
	build := func(width uint8, deps ...ID) *Obligation {
		t.Helper()
		o, err := New(Spec{Width: width, Nodes: []Node{{Op: Const, Sort: Bool, Value: 1}}, Dependencies: deps})
		if err != nil {
			t.Fatal(err)
		}
		return o
	}
	leaf := Located{build(64), Origin{"A", "entry"}}
	root := Located{build(64, leaf.Claim.ID()), Origin{"B", "call1"}}
	other := Located{root.Claim, Origin{"B", "call2"}}
	for i, bad := range [][]Located{nil, {{}}, {{&Obligation{}, leaf.Origin}}, {{leaf.Claim, Origin{}}}, {root}, {root, leaf}, {leaf, {build(32), root.Origin}}} {
		if _, err := NewClosure(bad); err == nil {
			t.Fatalf("accepted bad closure %d", i)
		}
	}
	c, err := NewClosure([]Located{leaf, root, other})
	if err != nil {
		t.Fatal(err)
	}
	id := root.Claim.ID()
	result, sites := c.Lookup(id)
	*root.Claim = Obligation{}
	*result = Obligation{}
	sites[0] = Origin{}
	got, origins := c.Lookup(id)
	if got.ID() != id || len(origins) != 2 || origins[0] != root.Origin || origins[1] != other.Origin {
		t.Fatal("lost identity or provenance")
	}
}

func TestAssumedIdentity(t *testing.T) {
	// An unused BV8 input, a Bool assumption, and a BV64 constant
	// shared across both operands of equality. Input graph starts at the constant.
	s := Spec{Width: 32, Inputs: []Sort{BV8, Bool}, Nodes: []Node{
		{Op: Const, Sort: BV64, Value: 0x0102030405060708},
		{Op: Arg, Sort: Bool, Value: 1},
		{Op: Eq, Sort: Bool, Args: []uint32{0, 0}},
	}, Assumptions: []uint32{1}, Conclusion: 2}
	o, err := New(s)
	if err != nil {
		t.Fatal(err)
	}
	expected, _ := hex.DecodeString("766572676f2e6f626c69676174696f6e0000000001000000012000000002020100000003010100000001020301020304050607080701000000010000000100000001000000000000000200000000")
	if !bytes.Equal(o.Bytes(), expected) {
		t.Fatalf("unexpected bytes %x", o.Bytes())
	}
	id := o.ID()
	if hex.EncodeToString(id[:]) != "734017f3ac6fbc6d3f262df2907e6cd712aa5ce120a7e1374189ee50084f53b9" {
		t.Fatalf("unexpected identity %x", id)
	}
}

func BenchmarkNew(b *testing.B) {
	for _, tc := range []struct {
		name  string
		depth int
	}{{"scalar", 2}, {"shared", 1024}} {
		b.Run(tc.name, func(b *testing.B) {
			s := Spec{Width: 64, Inputs: []Sort{Bool}, Nodes: []Node{{Op: Arg, Sort: Bool}}}
			for i := range uint32(tc.depth) {
				s.Nodes = append(s.Nodes, Node{Op: Eq, Sort: Bool, Args: []uint32{i, i}})
			}
			s.Conclusion = uint32(tc.depth)
			b.ReportAllocs()
			for b.Loop() {
				o, err := New(s)
				if err != nil {
					b.Fatal(err)
				}
				_ = o.ID()
			}
			o, _ := New(s)
			b.ReportMetric(float64(len(o.wire)), "wire-B")
		})
	}
}
