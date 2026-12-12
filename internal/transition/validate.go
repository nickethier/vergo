package transition

import (
	"fmt"
	"slices"
	"strconv"
)

// Bound the expanded tree, including repeated subexpressions. Depth also
// bounds traversal of malformed cycles in hand-constructed programs.
const (
	maxDepth = 128
	maxNodes = 4096
)

type validator struct {
	p      *Program
	count  int
	header bool // slot references are valid only after initialization
}

// Validate checks both arms of every branch and every simultaneous update.
// It does not establish safety of partial operations or termination.
func Validate(p *Program) error {
	if p == nil || p.Version != 1 {
		return fmt.Errorf("missing or unsupported transition IR")
	}
	if p.Bits != 32 && p.Bits != 64 {
		return fmt.Errorf("unsupported target int width %d", p.Bits)
	}
	if len(p.Slots) == 0 {
		return fmt.Errorf("missing header slots")
	}
	switch p.Result {
	case "uint8":
		for i, typ := range p.Inputs {
			if typ != "uint8" {
				return fmt.Errorf("input %d: expected uint8", i)
			}
		}
	case "int":
		if !slices.Equal(p.Inputs, []string{"[]uint64", "uint64"}) {
			return fmt.Errorf("expected index loop signature ([]uint64, uint64) int")
		}
	default:
		return fmt.Errorf("unsupported result type %q", p.Result)
	}
	v := validator{p: p}
	for i, s := range p.Slots {
		if s.Type != p.Result {
			return fmt.Errorf("slot %d: expected %s", i, p.Result)
		}
		if err := v.expr(s.Init, s.Type, 1); err != nil {
			return fmt.Errorf("slot %d initializer: %w", i, err)
		}
	}
	v.header = true
	return v.node(p.Step, 1)
}

func (v *validator) visit(depth int) error {
	v.count++
	if depth > maxDepth || v.count > maxNodes {
		return fmt.Errorf("transition exceeds depth %d or size %d", maxDepth, maxNodes)
	}
	return nil
}

func (v *validator) node(n *Node, depth int) error {
	if n == nil {
		return fmt.Errorf("missing transition node")
	}
	if err := v.visit(depth); err != nil {
		return err
	}
	if n.Kind == "branch" {
		if len(n.Values) != 0 {
			return fmt.Errorf("unexpected branch values")
		}
		if err := v.expr(n.Cond, "bool", depth+1); err != nil {
			return err
		}
		if err := v.node(n.Yes, depth+1); err != nil {
			return err
		}
		return v.node(n.No, depth+1)
	}
	if n.Cond != nil || n.Yes != nil || n.No != nil {
		return fmt.Errorf("unexpected branch fields on leaf")
	}
	switch n.Kind {
	case "return":
		if len(n.Values) != 1 {
			return fmt.Errorf("expected one result")
		}
		return v.expr(n.Values[0], v.p.Result, depth+1)
	case "next":
		if len(n.Values) != len(v.p.Slots) {
			return fmt.Errorf("got %d back-edge values for %d slots", len(n.Values), len(v.p.Slots))
		}
		for i, e := range n.Values {
			if err := v.expr(e, v.p.Slots[i].Type, depth+1); err != nil {
				return fmt.Errorf("back-edge value %d: %w", i, err)
			}
		}
		return nil
	default:
		return fmt.Errorf("unknown transition node %q", n.Kind)
	}
}

func (v *validator) expr(e *Expr, want string, depth int) error {
	if e == nil {
		return fmt.Errorf("missing %s expression", want)
	}
	if err := v.visit(depth); err != nil {
		return err
	}
	if e.Type != want {
		return fmt.Errorf("%s: expected %s, got %q", e.Pos, want, e.Type)
	}
	if e.Kind != "const" && e.Value != "" {
		return fmt.Errorf("%s: unexpected literal", e.Pos)
	}
	if e.Kind != "arg" && e.Kind != "slot" && e.Index != 0 {
		return fmt.Errorf("%s: unexpected index", e.Pos)
	}
	var typ, x, y string
	switch e.Kind {
	case "arg":
		if e.Index < 0 || e.Index >= len(v.p.Inputs) {
			return fmt.Errorf("%s: invalid input %d", e.Pos, e.Index)
		}
		typ = v.p.Inputs[e.Index]
	case "slot":
		if !v.header || e.Index < 0 || e.Index >= len(v.p.Slots) {
			return fmt.Errorf("%s: invalid slot %d", e.Pos, e.Index)
		}
		typ = v.p.Slots[e.Index].Type
	case "const":
		bits := 64
		switch want {
		case "uint8":
			bits = 8
		case "int":
			bits = v.p.Bits - 1
		case "uint64":
		default:
			return fmt.Errorf("%s: invalid constant type %s", e.Pos, want)
		}
		n, err := strconv.ParseUint(e.Value, 10, bits)
		if err != nil || strconv.FormatUint(n, 10) != e.Value {
			return fmt.Errorf("%s: invalid %s constant %.24q", e.Pos, want, e.Value)
		}
		typ = want
	case "+", "-", "/":
		typ, x, y = v.p.Result, v.p.Result, v.p.Result
		if e.Kind == "/" && (typ != "int" || e.Y == nil || e.Y.Kind != "const" || e.Y.Value == "0") {
			return fmt.Errorf("%s: division requires index operands and positive constant divisor", e.Pos)
		}
	case "len":
		typ, x = "int", "[]uint64"
	case "read":
		typ, x, y = "uint64", "[]uint64", "int"
	case "<", "<=", ">", ">=", "==", "!=":
		if e.X == nil || (e.X.Type != v.p.Result && !(v.p.Result == "int" && e.X.Type == "uint64")) {
			return fmt.Errorf("%s: invalid comparison type", e.Pos)
		}
		typ, x, y = "bool", e.X.Type, e.X.Type
	default:
		return fmt.Errorf("%s: unknown expression kind %q", e.Pos, e.Kind)
	}
	if typ != want {
		return fmt.Errorf("%s: %s produces %s, expected %s", e.Pos, e.Kind, typ, want)
	}
	if (x == "" && e.X != nil) || (y == "" && e.Y != nil) {
		return fmt.Errorf("%s: unexpected operands on %s", e.Pos, e.Kind)
	}
	if x != "" {
		if err := v.expr(e.X, x, depth+1); err != nil {
			return err
		}
	}
	if y != "" {
		return v.expr(e.Y, y, depth+1)
	}
	return nil
}
