package transition

import "testing"

func indexTransition() *Program {
	xs := &Expr{Kind: "arg", Type: "[]uint64"}
	key := &Expr{Kind: "arg", Type: "uint64", Index: 1}
	lo := &Expr{Kind: "slot", Type: "int"}
	hi := &Expr{Kind: "slot", Type: "int", Index: 1}
	delta := &Expr{Kind: "-", Type: "int", X: hi, Y: lo}
	mid := &Expr{Kind: "+", Type: "int", X: lo, Y: &Expr{Kind: "/", Type: "int", X: delta, Y: &Expr{Kind: "const", Type: "int", Value: "2"}}}
	return &Program{
		Version: 1, Bits: 32, Inputs: []string{"[]uint64", "uint64"}, Result: "int",
		Slots: []Slot{{"int", &Expr{Kind: "const", Type: "int", Value: "0"}}, {"int", &Expr{Kind: "len", Type: "int", X: xs}}},
		Step: &Node{Kind: "branch", Cond: &Expr{Kind: "<", Type: "bool", X: &Expr{Kind: "read", Type: "uint64", X: xs, Y: mid}, Y: key},
			Yes: &Node{Kind: "next", Values: []*Expr{mid, hi}},
			No:  &Node{Kind: "return", Values: []*Expr{lo}}},
	}
}

func TestInvalidTransitions(t *testing.T) {
	for _, valid := range []func() *Program{swappingLoop, indexTransition} {
		if err := Validate(valid()); err != nil {
			t.Fatal(err)
		}
		for label, mutate := range map[string]func(*Program){
			"version":                func(p *Program) { p.Version++ },
			"width":                  func(p *Program) { p.Bits = 16 },
			"no slots":               func(p *Program) { p.Slots = nil },
			"wrong signature":        func(p *Program) { p.Inputs[0] = "bool" },
			"result":                 func(p *Program) { p.Result = "bool" },
			"slot type":              func(p *Program) { p.Slots[0].Type = "bool" },
			"cyclic initializer":     func(p *Program) { p.Slots[0].Init = p.Step.No.Values[0] },
			"missing init":           func(p *Program) { p.Slots[0].Init = nil },
			"condition type":         func(p *Program) { p.Step.Cond.Type = "int" },
			"missing condition":      func(p *Program) { p.Step.Cond = nil },
			"missing arm":            func(p *Program) { p.Step.No = nil },
			"cyclic branch":          func(p *Program) { p.Step.Yes = p.Step },
			"bad next arity":         func(p *Program) { p.Step.Yes.Values = p.Step.Yes.Values[:1] },
			"bad next type":          func(p *Program) { p.Step.Yes.Values[0] = p.Step.Cond },
			"bad return count":       func(p *Program) { p.Step.No.Values = nil },
			"bad slot id":            func(p *Program) { p.Step.No.Values[0].Index = -1 },
			"bad arg id":             func(p *Program) { p.Inputs = nil },
			"trailing operand":       func(p *Program) { p.Step.No.Values[0].Y = p.Step.Cond },
			"unexpected value":       func(p *Program) { p.Step.Cond.Value = "0" },
			"unexpected index":       func(p *Program) { p.Step.Cond.Index = 1 },
			"unexpected values":      func(p *Program) { p.Step.Values = p.Step.No.Values },
			"unexpected leaf fields": func(p *Program) { p.Step.No.Cond = p.Step.Cond },
			"unknown kind":           func(p *Program) { p.Step.No.Kind = "panic" },
			"unknown op":             func(p *Program) { p.Step.Cond.Kind = "or" },
			"ill-typed comparison":   func(p *Program) { p.Step.Cond.X = p.Step.Cond },
			"missing operand":        func(p *Program) { p.Step.Cond.X = nil },
			"bad literal":            func(p *Program) { p.Step.No.Values[0] = &Expr{Kind: "const", Type: p.Result, Value: "00"} },
			"overflow":               func(p *Program) { p.Step.No.Values[0] = &Expr{Kind: "const", Type: p.Result, Value: "2147483648"} },
			"oversized tree": func(p *Program) {
				for range 13 {
					p.Step = &Node{Kind: "branch", Cond: p.Step.Cond, Yes: p.Step, No: p.Step}
				}
			},
		} {
			p := valid()
			mutate(p)
			if Validate(p) == nil {
				t.Errorf("%s accepted %s", p.Result, label)
			}
		}
	}
}

func TestRejectUnsupportedDivision(t *testing.T) {
	b := swappingLoop()
	b.Step.Yes.Values[2].Kind = "/"
	if Validate(b) == nil {
		t.Error("accepted byte division")
	}
	p := indexTransition()
	div := p.Step.Yes.Values[0].Y
	div.Y.Value = "0"
	if Validate(p) == nil {
		t.Error("accepted zero divisor")
	}
	div.Y = p.Step.No.Values[0]
	if Validate(p) == nil {
		t.Error("accepted variable divisor")
	}
}

func TestTargetWidth(t *testing.T) {
	p := indexTransition()
	p.Slots[0].Init.Value = "2147483648"
	if Validate(p) == nil {
		t.Error("accepted value exceeding 32-bit signed int")
	}
	p.Bits = 64
	if e := Validate(p); e != nil {
		t.Fatal(e)
	}
}
