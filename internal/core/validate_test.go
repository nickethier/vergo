package core_test

import (
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func constant(t, s string) *core.Expr { return &core.Expr{Op: "const", Type: t, Value: s} }

func fixture() *core.Program {
	id := &core.Program{Version: 1, Bits: 32, Function: "id", Inputs: []string{"uint64"}, Results: []string{"uint64"},
		Entry: &core.Node{Kind: "return", Values: []*core.Expr{{Op: "arg", Type: "uint64"}}}}
	i := &core.Expr{Op: "slot", Type: "int"}
	a := &core.Expr{Op: "slot", Type: "uint64", ID: 1}
	s := &core.Expr{Op: "arg", Type: "[]uint64"}
	read := &core.Expr{Op: "read", Type: "uint64", Args: []*core.Expr{s, i}}
	next := &core.Expr{Op: "+", Type: "int", Args: []*core.Expr{i, constant("int", "1")}}
	call := &core.Expr{Op: "call", Type: "uint64", Args: []*core.Expr{read}}
	return &core.Program{Version: 1, Bits: 32, Function: "scan", Inputs: []string{"[]uint64"}, Results: []string{"uint64", "bool"},
		Slots: []string{"int", "uint64"}, Callees: []*core.Program{id},
		Entry: &core.Node{Kind: "next", Values: []*core.Expr{constant("int", "0"), constant("uint64", "0")}},
		Step: &core.Node{Kind: "branch",
			Cond: &core.Expr{Op: "<", Type: "bool", Args: []*core.Expr{i, {Op: "len", Type: "int", Args: []*core.Expr{s}}}},
			Yes:  &core.Node{Kind: "next", Checks: []*core.Expr{read, call, next}, Values: []*core.Expr{next, call}},
			No:   &core.Node{Kind: "return", Values: []*core.Expr{a, constant("bool", "true")}},
		}}
}

func TestValidateIR(t *testing.T) {
	if err := core.Validate(fixture()); err != nil {
		t.Fatal(err)
	}
	for name, mutate := range map[string]func(*core.Program){
		"version":                  func(p *core.Program) { p.Version = 0 },
		"unknown sort":             func(p *core.Program) { p.Inputs = append(p.Inputs, "complex128") },
		"slot in entry":            func(p *core.Program) { p.Entry.Values[0] = p.Step.Cond.Args[0] },
		"no entry edge":            func(p *core.Program) { p.Entry = p.Step.No; p.Entry.Values[0] = constant("uint64", "1") },
		"missing step":             func(p *core.Program) { p.Step = nil },
		"wrong edge arity":         func(p *core.Program) { p.Step.Yes.Values = nil },
		"wrong result type":        func(p *core.Program) { p.Step.No.Values[1] = constant("int", "1") },
		"unreachable return arity": func(p *core.Program) { p.Step.Cond = constant("bool", "true"); p.Step.No.Values = nil },
		"dead operands":            func(p *core.Program) { p.Step.No.Checks = []*core.Expr{nil} },
		"wrong read index":         func(p *core.Program) { p.Step.Yes.Checks[0].Args[1] = constant("bool", "false") },
		"unknown operation":        func(p *core.Program) { p.Step.Cond.Op = "≠" },
		"missing condition":        func(p *core.Program) { p.Step.Cond = nil },
		"unexpected values":        func(p *core.Program) { p.Step.Values = p.Step.No.Values },
		"unexpected branch":        func(p *core.Program) { p.Step.No.No = p.Step.Yes },
		"bad conversion": func(p *core.Program) {
			p.Entry.Values[0] = &core.Expr{Op: "convert", Type: "int", Args: []*core.Expr{nil}}
		},
		"bad shift": func(p *core.Program) {
			p.Step.Yes.Values[0].Op = "<<"
			p.Step.Yes.Values[0].Args[1] = constant("bool", "true")
		},
		"constant metadata": func(p *core.Program) { p.Entry.Values[0].ID = 1 },
		"foreign slot":      func(p *core.Program) { p.Step.No.Values[0].ID = -1 },
		"extra argument":    func(p *core.Program) { p.Entry.Values[0].Args = []*core.Expr{constant("int", "1")} },
		"width mismatch":    func(p *core.Program) { p.Callees[0].Bits = 64 },
		"unbound call":      func(p *core.Program) { p.Step.Yes.Values[1].ID = -1 },
		"wrong parameter":   func(p *core.Program) { p.Step.Yes.Values[1].Args[0] = constant("uint8", "0") },
		"nil callee":        func(p *core.Program) { p.Callees[0] = nil },
		"recursive call":    func(p *core.Program) { p.Callees[0] = p },
		"node cycle":        func(p *core.Program) { p.Step.No = p.Step },
		"operand cycle":     func(p *core.Program) { e := p.Step.Yes.Values[0]; e.Args[1] = e },
		"expanded DAG": func(p *core.Program) {
			e := constant("uint64", "1")
			for range 16 {
				e = &core.Expr{Op: "+", Type: "uint64", Args: []*core.Expr{e, e}}
			}
			p.Entry.Values[1] = e
		},
	} {
		t.Run(name, func(t *testing.T) {
			p := fixture()
			mutate(p)
			if core.Validate(p) == nil {
				t.Fatal("accepted malformed program")
			}
		})
	}
}

func TestLiteralBoundaries(t *testing.T) {
	for _, tc := range []struct {
		bits           int
		typ, good, bad string
	}{
		{32, "uint8", "255", "256"},
		{32, "uint", "4294967295", "4294967296"},
		{32, "int", "-2147483648", "-2147483649"},
		{32, "int", "2147483647", "2147483648"},
		{64, "int", "-9223372036854775808", "-9223372036854775809"},
		{64, "uint64", "18446744073709551615", "18446744073709551616"},
		{64, "int", "0", "-0"},
		{64, "bool", "true", "1"},
		{64, "uint8", "1", "01"},
		{64, "uint64", "0", "0\n#eval 1"},
	} {
		e := constant(tc.typ, tc.good)
		p := &core.Program{Version: 1, Bits: tc.bits, Results: []string{tc.typ}, Entry: &core.Node{Kind: "return", Values: []*core.Expr{e}}}
		if err := core.Validate(p); err != nil {
			t.Fatalf("%+v: %v", tc, err)
		}
		e.Value = tc.bad
		if core.Validate(p) == nil {
			t.Fatalf("accepted %s literal %q", tc.typ, tc.bad)
		}
	}
}

func TestMissingCheck(t *testing.T) {
	p := evalLoad(t, ".", "slices", "Min")
	// This initial read previously ran behind a bounds check.
	found := false
	var drop func(*core.Node)
	drop = func(n *core.Node) {
		if n == nil || found {
			return
		}
		for i, e := range n.Checks {
			if e.Op == "read" {
				n.Checks = append(n.Checks[:i], n.Checks[i+1:]...)
				found = true
				return
			}
		}
		drop(n.Yes)
		drop(n.No)
	}
	drop(p.Entry)
	if !found {
		t.Fatal("no entry read")
	}
	if _, err := core.Render(p, "min"); err == nil {
		t.Fatal("accepted unguarded read")
	}
}
