package scan

import "testing"

func TestMalformedScans(t *testing.T) {
	for _, tc := range []struct {
		name, fn string
		mutate   func(*Program)
	}{
		{"unknown argument", "Equal", func(p *Program) { p.Entry.Cond.X.Arg = 2 }},
		{"key as slice", "Index", func(p *Program) { p.Step.Cond.Y.Arg = 1 }},
		{"negative index", "Index", func(p *Program) { p.Entry.I.Value = "-1" }},
		{"loop variable in initializer", "Min", func(p *Program) { p.Entry.No.I = &Expr{Kind: "i", Type: "int"} }},
		{"hidden side exit", "Min", func(p *Program) { p.Entry.Yes.No = p.Step }},
		{"cycle", "Equal", func(p *Program) { p.Entry.Yes = p.Entry }},
		{"bad literal", "Index", func(p *Program) { p.Step.No.Value.Value = "1+1" }},
		{"bad width", "Contains", func(p *Program) { p.Callee.Bits = 8 }},
		{"recursive callee", "Contains", func(p *Program) { p.Callee = p }},
		{"unbound call", "Contains", func(p *Program) { p.Callee = nil }},
		{"argument mismatch", "Contains", func(p *Program) { p.Callee.Inputs = []string{"[]uint64"} }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := Load(".", "slices", tc.fn)
			if err != nil {
				t.Fatal(err)
			}
			tc.mutate(p)
			if _, _, err := Render(p); err == nil {
				t.Fatal("invalid program reached renderer")
			}
			if _, err := Eval(p, nil, nil, 0); err == nil {
				t.Fatal("invalid program reached evaluator")
			}
		})
	}
}
