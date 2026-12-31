package logic

import (
	"bytes"
	"errors"
	"reflect"
	"testing"
)

func TestCanonicalOrderAndOwnership(t *testing.T) {
	s := Spec{
		Width: 32, Inputs: []Sort{Bool, Bool, BV8},
		Nodes: []Node{
			{Op: Arg, Sort: Bool}, {Op: Arg, Sort: Bool, Value: 1},
			{Op: Const, Sort: BV64, Value: ^uint64(0)}, // dead
			{Op: Not, Sort: Bool, Args: []uint32{0}},
			{Op: Arg, Sort: Bool},
			{Op: Not, Sort: Bool, Args: []uint32{4}},
			{Op: Ite, Sort: Bool, Args: []uint32{1, 3, 5}},
		},
		Assumptions: []uint32{1, 0, 1}, Conclusion: 6,
		Dependencies: []ID{{2}, {1, 255}},
	}
	want := Spec{
		Width: 32, Inputs: []Sort{Bool, Bool, BV8},
		Nodes: []Node{
			{Op: Arg, Sort: Bool, Value: 1}, {Op: Arg, Sort: Bool},
			{Op: Not, Sort: Bool, Args: []uint32{1}},
			{Op: Ite, Sort: Bool, Args: []uint32{0, 2, 2}},
		},
		Assumptions: []uint32{0, 1, 0}, Conclusion: 3,
		Dependencies: []ID{{1, 255}, {2}},
	}
	o, err := New(s)
	if err != nil {
		t.Fatal(err)
	}
	if s.Dependencies[0][0] != 2 || s.Nodes[6].Args[0] != 1 {
		t.Fatal("mutated constructor input")
	}
	s.Inputs[0] = BV64
	s.Nodes[0].Op = 0
	s.Nodes[6].Args[0] = 99
	s.Assumptions[0] = 99
	s.Dependencies[0][0] = 99
	got := o.Spec()
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("got %+v, want %+v", got, want)
	}
	got.Inputs[0] = BV64
	got.Nodes[0].Op = 0
	got.Nodes[3].Args[0] = 99
	got.Assumptions[0] = 99
	got.Dependencies[0][0] = 99
	wire := o.Bytes()
	wire[0] ^= 1
	other, err := New(want)
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(o.Spec(), want) || !bytes.Equal(o.Bytes(), other.Bytes()) || o.ID() != other.ID() {
		t.Fatal("canonical data changed or alternate construction differs")
	}
}

func TestCanonicalRejectsInvalidDeadNodes(t *testing.T) {
	s := Spec{Width: 64, Inputs: []Sort{BV8}, Nodes: []Node{
		{Op: Const, Sort: Bool}, {Op: Const, Sort: BV8}, {Op: Const, Sort: BV64},
	}}
	for _, bad := range []Node{
		{}, {Op: 255, Sort: Bool},
		{Op: Const, Sort: 0}, {Op: Const, Sort: Bool, Value: 2}, {Op: Const, Sort: BV8, Value: 256},
		{Op: Const, Sort: BV64, Args: []uint32{0}},
		{Op: Arg, Sort: Bool}, {Op: Arg, Sort: BV8, Value: 1}, {Op: Arg, Sort: BV8, Value: ^uint64(0)},
		{Op: Arg, Sort: BV8, Args: []uint32{1}},
		{Op: Add, Sort: BV8, Args: []uint32{1, 2}},
		{Op: Sub, Sort: BV64, Args: []uint32{1, 1}},
		{Op: Lt, Sort: Bool, Args: []uint32{0, 0}},
		{Op: Le, Sort: BV8, Args: []uint32{1, 1}},
		{Op: Eq, Sort: Bool, Args: []uint32{1, 2}},
		{Op: Not, Sort: Bool, Args: []uint32{0}, Value: 1},
		{Op: Not, Sort: Bool, Args: []uint32{1}},
		{Op: Not, Sort: Bool, Args: []uint32{3}},
		{Op: Not, Sort: Bool, Args: []uint32{^uint32(0)}},
		{Op: Not, Sort: Bool},
		{Op: Ite, Sort: Bool, Args: []uint32{1, 0, 0}},
		{Op: Ite, Sort: BV8, Args: []uint32{0, 1, 2}},
		{Op: Ite, Sort: BV64, Args: []uint32{0, 1, 1}},
		{Op: Ite, Sort: Bool, Args: []uint32{0, 0, 0, 0}},
	} {
		m := s
		m.Nodes = append(s.Nodes, bad)
		if _, err := New(m); err == nil {
			t.Errorf("accepted %+v", bad)
		}
	}
}

func TestCanonicalRejectsInvalidSpec(t *testing.T) {
	nodes := []Node{{Op: Const, Sort: Bool}, {Op: Const, Sort: BV8}}
	for _, s := range []Spec{
		{Width: 64}, {Width: 8, Nodes: nodes}, {Width: 64, Nodes: nodes, Inputs: []Sort{99}},
		{Width: 64, Nodes: nodes, Conclusion: 1}, {Width: 64, Nodes: nodes, Conclusion: 2},
		{Width: 64, Nodes: nodes, Assumptions: []uint32{1}},
		{Width: 64, Nodes: nodes, Assumptions: []uint32{^uint32(0)}},
		{Width: 64, Nodes: nodes, Dependencies: []ID{{1}, {2}, {1}}},
	} {
		if _, err := New(s); err == nil {
			t.Errorf("accepted %+v", s)
		}
	}
}

func TestCanonicalLimits(t *testing.T) {
	for _, s := range []Spec{
		{Nodes: make([]Node, MaxItems+1)}, {Inputs: make([]Sort, MaxItems+1)},
		{Assumptions: make([]uint32, MaxItems+1)}, {Dependencies: make([]ID, MaxItems+1)},
	} {
		if _, err := New(s); !errors.Is(err, ErrLimit) {
			t.Errorf("expected limit error, got %v", err)
		}
	}
	// Naive traversal unfolds an exponential number of subtrees.
	nodes := make([]Node, MaxItems)
	nodes[0] = Node{Op: Const, Sort: Bool}
	for i := uint32(1); i < MaxItems; i++ {
		nodes[i] = Node{Op: Eq, Sort: Bool, Args: []uint32{i - 1, i - 1}}
	}
	o, err := New(Spec{Width: 64, Nodes: nodes, Conclusion: MaxItems - 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(o.spec.Nodes) != MaxItems || o.spec.Conclusion != MaxItems-1 {
		t.Fatal("lost shared nodes")
	}
}
