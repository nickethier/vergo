// Package lean renders a checked acyclic IR program as a standalone Lean model.
package lean

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/ir"
)

const modulus = "18446744073709551616"

const header = `import Std

inductive Outcome where
  | flag (b : Bool)
  | number (n : Nat)
  | divideByZero
  deriving DecidableEq, Repr

-- Contracts restrict uint64 inputs to [0, 2^64) and Bool inputs to {0, 1}.
-- Dead SSA results (including divisions) must retain their panic guards.
set_option linter.unusedVariables false in
def implementation`

// Render assumes p has passed IR validation. Each block is a local function
// taking its phi arguments and any other live-in SSA values. Defining callees
// first lets Lean check termination without fuel or recursive definitions.
func Render(p *ir.Program) (string, error) {
	order, free := layout(p)
	types := make(map[int]string)
	var out strings.Builder
	out.WriteString(header)
	for i, t := range p.Inputs {
		fmt.Fprintf(&out, " (v%d : Nat)", i)
		types[i] = t
	}
	out.WriteString(" : Outcome :=\n")
	for i, t := range p.Inputs {
		if t == "bool" {
			fmt.Fprintf(&out, "  let v%d : Bool := decide (v%d = 1)\n", i, i)
		}
	}
	for _, b := range p.Blocks {
		for _, v := range b.Params {
			types[v.ID] = v.Type
		}
		for _, v := range b.Ops {
			types[v.ID] = v.Type
		}
	}
	for _, id := range order {
		b := p.Blocks[id]
		fmt.Fprintf(&out, "  let block%d", id)
		bind := func(v int) { fmt.Fprintf(&out, " (v%d : %s)", v, leanType(types[v])) }
		for _, v := range b.Params {
			bind(v.ID)
		}
		for _, v := range free[id] {
			bind(v)
		}
		out.WriteString(" : Outcome :=\n")
		for _, op := range b.Ops {
			rhs, err := expression(op)
			if err != nil {
				return "", fmt.Errorf("block %d value %d: %w", id, op.ID, err)
			}
			// Guard the continuation even if the SSA result is dead. The
			// branch stays inside its own block to preserve short circuiting.
			if op.Kind == "/" || op.Kind == "%" {
				fmt.Fprintf(&out, "    if v%d = 0 then .divideByZero else\n", op.Args[1])
			}
			fmt.Fprintf(&out, "    let v%d : %s := %s\n", op.ID, leanType(op.Type), rhs)
		}
		call := func(edge ir.Edge) {
			fmt.Fprintf(&out, "block%d", edge.Target)
			for _, v := range edge.Args {
				fmt.Fprintf(&out, " v%d", v)
			}
			for _, v := range free[edge.Target] {
				fmt.Fprintf(&out, " v%d", v)
			}
		}
		t := b.Term
		out.WriteString("    ")
		switch t.Kind {
		case "return":
			if p.Result == "bool" {
				fmt.Fprintf(&out, ".flag v%d", t.Value)
			} else {
				fmt.Fprintf(&out, ".number v%d", t.Value)
			}
		case "jump":
			call(t.Edges[0])
		case "if":
			fmt.Fprintf(&out, "if v%d then ", t.Value)
			call(t.Edges[0])
			out.WriteString(" else ")
			call(t.Edges[1])
		default:
			return "", fmt.Errorf("block %d: unsupported terminator %q", id, t.Kind)
		}
		out.WriteByte('\n')
	}
	out.WriteString("  block0\n")
	return out.String(), nil
}

// layout computes postorder and the non-parameter dependencies of each block.
// Input values are already in lexical scope. Sort all other captures by SSA ID
// so incoming edges agree on parameter order and output is reproducible.
func layout(p *ir.Program) ([]int, [][]int) {
	var order []int
	seen := make([]bool, len(p.Blocks))
	free := make([][]int, len(p.Blocks))
	var visit func(int)
	visit = func(id int) {
		if seen[id] {
			return
		}
		seen[id] = true
		b := p.Blocks[id]
		need := map[int]bool{}
		for _, e := range b.Term.Edges {
			visit(e.Target)
			for _, v := range free[e.Target] {
				need[v] = true
			}
			for _, v := range e.Args {
				need[v] = true
			}
		}
		if b.Term.Kind != "jump" {
			need[b.Term.Value] = true
		}
		for _, op := range b.Ops {
			for _, v := range op.Args {
				need[v] = true
			}
		}
		for _, op := range b.Ops {
			delete(need, op.ID)
		}
		for _, v := range b.Params {
			delete(need, v.ID)
		}
		for v := range need {
			if v >= len(p.Inputs) {
				free[id] = append(free[id], v)
			}
		}
		slices.Sort(free[id])
		order = append(order, id)
	}
	visit(0)
	return order, free
}

func leanType(t string) string {
	if t == "bool" {
		return "Bool"
	}
	return "Nat"
}

func expression(op ir.Op) (string, error) {
	switch op.Kind {
	case "const":
		if op.Type == "bool" {
			if op.Value != "true" && op.Value != "false" {
				return "", fmt.Errorf("invalid bool literal %q", op.Value)
			}
			return op.Value, nil
		}
		n, err := strconv.ParseUint(op.Value, 10, 64)
		return strconv.FormatUint(n, 10), err
	case "!":
		return fmt.Sprintf("!v%d", op.Args[0]), nil
	}
	if len(op.Args) != 2 {
		return "", fmt.Errorf("expected two operands for %q", op.Kind)
	}
	x, y := fmt.Sprintf("v%d", op.Args[0]), fmt.Sprintf("v%d", op.Args[1])
	switch op.Kind {
	case "+", "*":
		return fmt.Sprintf("(%s %s %s) %% %s", x, op.Kind, y, modulus), nil
	case "-":
		return fmt.Sprintf("if %s ≤ %s then %s - %s else %s + %s - %s", y, x, x, y, modulus, x, y), nil
	case "/", "%":
		return fmt.Sprintf("%s %s %s", x, op.Kind, y), nil
	case "==", "!=", "<", "<=", ">", ">=":
		cmp := map[string]string{"==": "=", "!=": "≠", "<": "<", "<=": "≤", ">": ">", ">=": "≥"}
		return fmt.Sprintf("decide (%s %s %s)", x, cmp[op.Kind], y), nil
	default:
		return "", fmt.Errorf("unsupported operation %q", op.Kind)
	}
}
