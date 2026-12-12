package transition

import (
	"errors"
	"testing"
)

// A state swap distinguishes parallel back edges from an in-place update.
func swappingLoop() *Program {
	arg := func(i int) *Expr { return &Expr{Kind: "arg", Type: "uint8", Index: i} }
	slot := func(i int) *Expr { return &Expr{Kind: "slot", Type: "uint8", Index: i} }
	dec := &Expr{Kind: "-", Type: "uint8", X: slot(2), Y: &Expr{Kind: "const", Type: "uint8", Value: "1"}}
	return &Program{
		Version: 1, Bits: 64, Inputs: []string{"uint8", "uint8", "uint8"}, Result: "uint8",
		Slots: []Slot{{"uint8", arg(0)}, {"uint8", arg(1)}, {"uint8", arg(2)}},
		Step: &Node{Kind: "branch", Cond: &Expr{Kind: "!=", Type: "bool", X: slot(2), Y: &Expr{Kind: "const", Type: "uint8", Value: "0"}},
			Yes: &Node{Kind: "next", Values: []*Expr{slot(1), slot(0), dec}},
			No:  &Node{Kind: "return", Values: []*Expr{slot(1)}}},
	}
}

func TestEvalParallelAndFuel(t *testing.T) {
	p := swappingLoop()
	for i := 0; i < 256; i++ {
		inputs := []uint8{41, 73, uint8(i)}
		got, err := Eval(p, inputs, i+1)
		if err != nil || got != inputs[1-i%2] {
			t.Fatalf("swap %d: %d, %v", i, got, err)
		}
		if _, err := Eval(p, inputs, i); !errors.Is(err, ErrFuel) {
			t.Fatalf("budget %d: %v", i, err)
		}
	}
	if _, err := Eval(p, []uint8{41}, 1); err == nil {
		t.Fatal("accepted missing inputs")
	}
	if _, err := Eval(indexTransition(), []uint8{1, 2}, 1); err == nil {
		t.Fatal("accepted index loop")
	}
	if _, err := Eval(nil, nil, 1); err == nil {
		t.Fatal("accepted invalid program")
	}
}

func TestEvalComparisons(t *testing.T) {
	cases := map[string]func(uint8, uint8) bool{
		"<":  func(a, b uint8) bool { return a < b },
		"<=": func(a, b uint8) bool { return a <= b },
		">":  func(a, b uint8) bool { return a > b },
		">=": func(a, b uint8) bool { return a >= b },
		"==": func(a, b uint8) bool { return a == b },
		"!=": func(a, b uint8) bool { return a != b },
	}
	for kind, want := range cases {
		p := swappingLoop()
		p.Step.Cond.Kind = kind
		p.Step.Cond.Y = &Expr{Kind: "slot", Type: "uint8"}
		p.Step.Yes = &Node{Kind: "return", Values: []*Expr{{Kind: "const", Type: "uint8", Value: "1"}}}
		p.Step.No = &Node{Kind: "return", Values: []*Expr{{Kind: "const", Type: "uint8", Value: "0"}}}
		for _, x := range []uint8{0, 1, 255} {
			for _, y := range []uint8{0, 1, 255} {
				got, err := Eval(p, []uint8{y, 0, x}, 1)
				if err != nil || (got == 1) != want(x, y) {
					t.Fatalf("%d %s %d: %d, %v", x, kind, y, got, err)
				}
			}
		}
	}
}

func TestEvalModularInitializer(t *testing.T) {
	p := swappingLoop()
	p.Slots[1].Init = &Expr{Kind: "-", Type: "uint8", X: p.Slots[0].Init, Y: p.Slots[1].Init}
	if value, e := Eval(p, []uint8{0, 1, 0}, 1); e != nil || value != 255 {
		t.Fatalf("0-1=%d, %v", value, e)
	}
}
