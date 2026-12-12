package ir

import (
	"fmt"
	"strconv"
)

// Validate checks all blocks, including both outcomes of constant branches.
// A successful check guarantees that every read is defined on every path.
func Validate(p *Program) error {
	if p == nil {
		return fmt.Errorf("nil program")
	}
	if p.Version != Version {
		return fmt.Errorf("unsupported IR version %d", p.Version)
	}
	if !scalar(p.Result) {
		return fmt.Errorf("unsupported result type %q", p.Result)
	}
	if len(p.Blocks) == 0 {
		return fmt.Errorf("missing entry block")
	}
	if len(p.Blocks[0].Params) != 0 {
		return fmt.Errorf("entry block cannot have parameters")
	}
	dom, err := dominators(p.Blocks)
	if err != nil {
		return err
	}

	// IDs can be sparse. Register all declarations before resolving uses so
	// neither block storage order nor value numbering affects dominance.
	type def struct {
		typ          string
		block, index int
	}
	defs := make(map[int]def)
	declare := func(id int, typ string, block, index int) error {
		if id < 0 || !scalar(typ) {
			return fmt.Errorf("invalid declaration %d of type %q", id, typ)
		}
		if _, ok := defs[id]; ok {
			return fmt.Errorf("duplicate value ID %d", id)
		}
		defs[id] = def{typ, block, index}
		return nil
	}
	for id, typ := range p.Inputs {
		if err := declare(id, typ, 0, -1); err != nil {
			return fmt.Errorf("input %d: %w", id, err)
		}
	}
	for b, block := range p.Blocks {
		for _, param := range block.Params {
			if err := declare(param.ID, param.Type, b, -1); err != nil {
				return fmt.Errorf("block %d parameter: %w", b, err)
			}
		}
		for i, op := range block.Ops {
			if err := declare(op.ID, op.Type, b, i); err != nil {
				return fmt.Errorf("block %d op %d (%s): %w", b, i, op.Pos, err)
			}
		}
	}

	for b, block := range p.Blocks {
		use := func(id, index int) (string, error) {
			d, ok := defs[id]
			if !ok {
				return "", fmt.Errorf("undefined value %d", id)
			}
			if d.block == b {
				if d.index >= index {
					return "", fmt.Errorf("value %d read before definition", id)
				}
			} else if !dom.dominates(d.block, b) {
				return "", fmt.Errorf("value %d from block %d does not dominate use", id, d.block)
			}
			return d.typ, nil
		}
		for i, op := range block.Ops {
			if err := checkOp(op, func(id int) (string, error) { return use(id, i) }); err != nil {
				return fmt.Errorf("block %d op %d (%s): %w", b, i, op.Pos, err)
			}
		}
		t := block.Term
		want := p.Result
		if t.Kind == "if" {
			want = "bool"
		}
		check := func(id int, typ string) error {
			got, err := use(id, len(block.Ops))
			if err != nil {
				return err
			}
			if typ != got {
				return fmt.Errorf("value %d has type %s, want %s", id, got, typ)
			}
			return nil
		}
		if t.Kind != "jump" {
			if err := check(t.Value, want); err != nil {
				return fmt.Errorf("block %d %s (%s): %w", b, t.Kind, t.Pos, err)
			}
		}
		for e, edge := range t.Edges {
			params := p.Blocks[edge.Target].Params
			if len(edge.Args) != len(params) {
				return fmt.Errorf("block %d edge %d to %d has %d arguments, want %d", b, e, edge.Target, len(edge.Args), len(params))
			}
			// All arguments are evaluated in the predecessor's environment.
			for i, id := range edge.Args {
				if err := check(id, params[i].Type); err != nil {
					return fmt.Errorf("block %d edge %d argument %d: %w", b, e, i, err)
				}
			}
		}
	}
	return nil
}

func scalar(typ string) bool { return typ == "uint64" || typ == "bool" }

func constant(typ, value string) (uint64, error) {
	switch typ {
	case "bool":
		switch value {
		case "true":
			return 1, nil
		case "false":
			return 0, nil
		}
	case "uint64":
		if n, err := strconv.ParseUint(value, 10, 64); err == nil && strconv.FormatUint(n, 10) == value {
			return n, nil
		}
	}
	return 0, fmt.Errorf("invalid %s constant %q", typ, value)
}

func checkOp(op Op, use func(int) (string, error)) error {
	if op.Kind == "const" {
		if len(op.Args) != 0 {
			return fmt.Errorf("constant takes no arguments")
		}
		_, err := constant(op.Type, op.Value)
		return err
	}
	if op.Value != "" {
		return fmt.Errorf("unexpected literal for %q", op.Kind)
	}
	arity, operand, result := 2, "uint64", "uint64"
	switch op.Kind {
	case "+", "-", "*", "/", "%":
	case "<", "<=", ">", ">=":
		result = "bool"
	case "==", "!=":
		operand, result = "", "bool" // Either scalar type, but both operands must match.
	case "!":
		arity, operand, result = 1, "bool", "bool"
	default:
		return fmt.Errorf("unsupported operator %q", op.Kind)
	}
	if len(op.Args) != arity || op.Type != result {
		return fmt.Errorf("%q requires %d arguments and result type %s", op.Kind, arity, result)
	}
	for _, id := range op.Args {
		typ, err := use(id)
		if err != nil {
			return err
		}
		if operand == "" {
			operand = typ
		}
		if typ != operand {
			return fmt.Errorf("%q operand %d has type %s, want %s", op.Kind, id, typ, operand)
		}
	}
	return nil
}

type domTree struct {
	parent, depth []int
}

func (d domTree) dominates(a, b int) bool {
	for d.depth[b] > d.depth[a] {
		b = d.parent[b]
	}
	return a == b
}

// In a DAG, a block's immediate dominator is the lowest common ancestor
// of its predecessors. Build the tree as blocks become ready in Kahn order.
func dominators(blocks []Block) (domTree, error) {
	n := len(blocks)
	pending := make([]int, n)
	for b, block := range blocks {
		t := block.Term
		arity := 0
		switch t.Kind {
		case "return":
		case "if":
			arity = 2
		case "jump":
			arity = 1
			if t.Value != 0 {
				return domTree{}, fmt.Errorf("block %d: jump must have zero value", b)
			}
		default:
			return domTree{}, fmt.Errorf("block %d: unsupported terminator %q", b, t.Kind)
		}
		if len(t.Edges) != arity {
			return domTree{}, fmt.Errorf("block %d: %s requires %d edges", b, t.Kind, arity)
		}
		for _, e := range t.Edges {
			if e.Target < 0 || e.Target >= n {
				return domTree{}, fmt.Errorf("block %d: invalid target %d", b, e.Target)
			}
			pending[e.Target]++
		}
	}
	if pending[0] != 0 {
		return domTree{}, fmt.Errorf("entry block has incoming edges")
	}
	tree := domTree{make([]int, n), make([]int, n)}
	for i := 1; i < n; i++ {
		tree.parent[i] = -1
	}
	queue := []int{0}
	for i := 0; i < len(queue); i++ {
		b := queue[i]
		for _, edge := range blocks[b].Term.Edges {
			to := edge.Target
			a, c := tree.parent[to], b
			if a >= 0 {
				for a != c {
					if tree.depth[a] > tree.depth[c] {
						a = tree.parent[a]
					} else {
						c = tree.parent[c]
					}
				}
			}
			tree.parent[to] = c
			pending[to]--
			if pending[to] == 0 {
				tree.depth[to] = tree.depth[c] + 1
				queue = append(queue, to)
			}
		}
	}
	if len(queue) != n {
		return domTree{}, fmt.Errorf("cycle or unreachable block")
	}
	return tree, nil
}
