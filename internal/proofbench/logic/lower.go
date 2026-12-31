// Package logic lowers total scalar rule programs for the proof experiment.
package logic

import (
	"fmt"
	"strconv"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/proofbench"
)

var sorts = map[string]string{"uint8": "u8", "uint64": "u64", "bool": "bool"}
var operations = map[string]string{"+": "add", "-": "sub", "<": "lt", "<=": "le", ">": "lt", ">=": "le", "==": "eq", "!": "not"}

type key struct {
	op, sort, value string
	arity           int
	args            [3]int
}

type builder struct {
	goal proofbench.Goal
	ids  map[key]int
	work int
}

func (b *builder) intern(op, sort, value string, args ...int) int {
	k := key{op: op, sort: sort, value: value, arity: len(args)}
	copy(k.args[:], args)
	if i, ok := b.ids[k]; ok {
		return i
	}
	i := len(b.goal.Nodes)
	b.ids[k] = i
	b.goal.Nodes = append(b.goal.Nodes, proofbench.Node{Op: op, Sort: sort, Value: value, Args: append([]int{}, args...)})
	return i
}

// Lower inlines acyclic, single-result scalar calls. A call can appear in
// both Checks and Values. Interning shares the two lowered occurrences.
func Lower(p *core.Program) (proofbench.Goal, error) {
	var empty proofbench.Goal
	if p == nil {
		return empty, fmt.Errorf("missing program")
	}
	if err := core.Validate(p); err != nil {
		return empty, err
	}
	if len(p.Results) != 1 || p.Results[0] != "bool" {
		return empty, fmt.Errorf("expected boolean rule")
	}
	b := builder{ids: make(map[key]int), work: 1 << 17}
	b.goal.Name = p.Function
	b.goal.Inputs = make([]string, len(p.Inputs))
	args := make([]int, len(p.Inputs))
	for i, t := range p.Inputs {
		b.goal.Inputs[i] = sorts[t]
		args[i] = b.intern("arg", sorts[t], strconv.Itoa(i))
	}
	root, err := b.call(p, args)
	if err != nil {
		return empty, fmt.Errorf("%s: %w", p.Function, err)
	}
	b.goal.Root = root
	return b.goal, nil
}

func (b *builder) call(p *core.Program, args []int) (int, error) {
	if p.Step != nil || p.Recursive || len(p.Blocks) > 0 {
		return 0, fmt.Errorf("unsupported loop, recursion or jump in %s", p.Function)
	}
	if len(p.Unknown) > 0 || p.Erased != 0 || p.FailureState || p.Writable || p.WritableReceiver ||
		p.ReadOnlyReceiver || len(p.ReceiverStores) > 0 || len(p.Variables) > 0 || p.NonNilInputs {
		return 0, fmt.Errorf("unsupported effects or assumptions in %s", p.Function)
	}
	if len(p.Results) != 1 || sorts[p.Results[0]] == "" {
		return 0, fmt.Errorf("unsupported results %v in %s", p.Results, p.Function)
	}
	for _, s := range p.Inputs {
		if sorts[s] == "" {
			return 0, fmt.Errorf("unsupported input %s", s)
		}
	}
	return b.branch(p, args, p.Entry)
}

func (b *builder) branch(p *core.Program, args []int, n *core.Node) (int, error) {
	// Even discarded results must be total. Reject every check outside
	// the same fragment as the returned expression.
	for _, e := range n.Checks {
		if _, err := b.expr(p, args, e); err != nil {
			return 0, err
		}
	}
	switch n.Kind {
	case "return":
		return b.expr(p, args, n.Values[0])
	case "branch":
		c, err := b.expr(p, args, n.Cond)
		if err != nil {
			return 0, err
		}
		yes, err := b.branch(p, args, n.Yes)
		if err != nil {
			return 0, err
		}
		no, err := b.branch(p, args, n.No)
		if err != nil {
			return 0, err
		}
		return b.intern("ite", sorts[p.Results[0]], "", c, yes, no), nil
	default:
		return 0, fmt.Errorf("unsupported control flow %s", n.Kind)
	}
}

func (b *builder) expr(p *core.Program, args []int, e *core.Expr) (int, error) {
	b.work--
	if b.work < 0 {
		return 0, fmt.Errorf("scalar inlining limit exceeded")
	}
	s := sorts[e.Type]
	if s == "" {
		return 0, fmt.Errorf("unsupported type %s", e.Type)
	}
	switch e.Op {
	case "arg":
		return args[e.ID], nil
	case "const":
		return b.intern("const", s, e.Value), nil
	}
	op := operations[e.Op]
	if op == "" && e.Op != "call" {
		return 0, fmt.Errorf("unsupported operation %s", e.Op)
	}
	children := make([]int, len(e.Args))
	for i, a := range e.Args {
		id, err := b.expr(p, args, a)
		if err != nil {
			return 0, err
		}
		children[i] = id
	}
	if e.Op == "call" {
		return b.call(p.Callees[e.ID], children)
	}
	if e.Op == ">" || e.Op == ">=" {
		children[0], children[1] = children[1], children[0]
	}
	return b.intern(op, s, "", children...), nil
}
