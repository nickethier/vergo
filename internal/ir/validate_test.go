package ir

import "testing"

func TestMalformed(t *testing.T) {
	if Validate(nil) == nil {
		t.Fatal("nil program")
	}
	for name, change := range map[string]func(*Program){
		"wrongVersion":        func(p *Program) { p.Version++ },
		"missingEntry":        func(p *Program) { p.Blocks = nil },
		"entryParams":         func(p *Program) { p.Blocks[0].Params = p.Blocks[1].Params },
		"unknownResult":       func(p *Program) { p.Result = "int" },
		"unknownInput":        func(p *Program) { p.Inputs[0] = "string" },
		"negativeID":          func(p *Program) { p.Blocks[1].Params[0].ID = -1 },
		"duplicateInput":      func(p *Program) { p.Blocks[2].Ops[0].ID = 0 },
		"duplicateParam":      func(p *Program) { p.Blocks[2].Ops[0].ID = 4 },
		"undefined":           func(p *Program) { p.Blocks[2].Ops[0].Args[0] = 99 },
		"selfUse":             func(p *Program) { p.Blocks[2].Ops[0].Args[0] = 5 },
		"nondominatingReturn": func(p *Program) { p.Blocks[1].Term.Value = 5 },
		"nondominatingEdge":   func(p *Program) { p.Blocks[3].Term.Edges[0].Args[0] = 5 },
		"readTargetParam":     func(p *Program) { p.Blocks[3].Term.Edges[0].Args[0] = 4 },
		"mixedEquality": func(p *Program) {
			p.Blocks[2].Ops[0] = Op{ID: 5, Kind: "==", Type: "bool", Args: []int{0, 2}}
			p.Blocks[2].Term.Edges[0].Args[0] = 0
		},
		"unsupportedOp":   func(p *Program) { p.Blocks[2].Ops[0].Kind = "&" },
		"badOperandCount": func(p *Program) { p.Blocks[2].Ops[0].Args = nil },
		"opResult":        func(p *Program) { p.Blocks[2].Ops[0].Kind = "<" },
		"opValue":         func(p *Program) { p.Blocks[2].Ops[0].Value = "1" },
		"condition":       func(p *Program) { p.Blocks[0].Term.Value = 1 },
		"returnType":      func(p *Program) { p.Result = "bool" },
		"term":            func(p *Program) { p.Blocks[0].Term.Kind = "switch" },
		"jumpValue":       func(p *Program) { p.Blocks[2].Term.Value = 1 },
		"edgeCount":       func(p *Program) { p.Blocks[0].Term.Edges = nil },
		"edgeArity":       func(p *Program) { p.Blocks[2].Term.Edges[0].Args = nil },
		"edgeType":        func(p *Program) { p.Blocks[2].Term.Edges[0].Args[0] = 2 },
		"negativeTarget":  func(p *Program) { p.Blocks[2].Term.Edges[0].Target = -1 },
		"targetRange":     func(p *Program) { p.Blocks[2].Term.Edges[0].Target = len(p.Blocks) },
		"cycle":           func(p *Program) { p.Blocks[2].Term.Edges[0] = Edge{Target: 2} },
		"entryCycle":      func(p *Program) { p.Blocks[2].Term.Edges[0] = Edge{Target: 0} },
		"unreachable":     func(p *Program) { p.Blocks = append(p.Blocks, Block{Term: Term{Kind: "return"}}) },
	} {
		t.Run(name, func(t *testing.T) {
			p := diamond()
			change(p)
			if Validate(p) == nil {
				t.Fatal("unexpectedly accepted")
			}
			if _, err := Eval(p, []uint64{1, 1, 0}); err == nil {
				t.Fatal("invalid IR executed")
			}
		})
	}
}

func TestNestedJoin(t *testing.T) {
	// The immediate dominator of the join is below entry. Both predecessors
	// inherit a value through this non-entry dominator.
	p := diamond()
	p.Blocks = append(p.Blocks, Block{Term: p.Blocks[0].Term, Ops: []Op{{ID: 6, Kind: "const", Type: "uint64", Value: "0"}}})
	p.Blocks[0].Term = Term{Kind: "jump", Edges: []Edge{{Target: 4}}}
	p.Blocks[1].Term.Value = 6
	if err := Validate(p); err != nil {
		t.Fatal(err)
	}
}
