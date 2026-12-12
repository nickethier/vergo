package loop

import (
	"fmt"
	"strconv"
)

// Count shared subtrees once per use, just as a tree renderer expands them.
// The depth bound also catches cyclic inputs before exhausting the stack.
const (
	maxDepth    = 128
	maxTreeSize = 4096
)

type validator struct {
	bits   int
	size   int
	helper *Helper
	calls  int
}

// Validate checks both sides of each branch, including unreachable expressions.
// It does not establish termination or prove that runtime guards hold.
func Validate(p *Program) error {
	if p == nil {
		return fmt.Errorf("nil loop program")
	}
	if p.Version != 1 {
		return fmt.Errorf("unsupported loop version %d", p.Version)
	}
	if p.Bits != 32 && p.Bits != 64 {
		return fmt.Errorf("unsupported int width %d", p.Bits)
	}
	v := validator{bits: p.Bits}
	for i, e := range p.Init {
		if err := v.expr(e, "int", 1); err != nil {
			return fmt.Errorf("init %d: %w", i, err)
		}
	}
	if p.Init[0].Kind != "const" || p.Init[0].Value != "0" || p.Init[1].Kind != "len" {
		return fmt.Errorf("loop requires initial bounds (0, len)")
	}
	if p.Helper == nil {
		return v.node(p.Step, 1)
	}
	// Restrict the sole call to the successful edge of lo < hi. Its result
	// is in scope only in this subtree. The helper itself cannot call back.
	if p.Helper.Name == "" {
		return fmt.Errorf("missing helper identity")
	}
	if err := v.expr(p.Helper.Body, "int", 1); err != nil {
		return err
	}
	if !helperOnly(p.Helper.Body) {
		return fmt.Errorf("invalid helper operand")
	}
	n := p.Step
	if n == nil || n.Kind != "branch" || n.A != nil || n.B != nil {
		return fmt.Errorf("expected loop guard")
	}
	if err := v.expr(n.Cond, "bool", 1); err != nil {
		return err
	}
	if n.Cond.Kind != "<" || n.Cond.X.Kind != "lo" || n.Cond.Y.Kind != "hi" {
		return fmt.Errorf("expected lo < hi for helper")
	}
	if err := v.node(n.No, 1); err != nil {
		return err
	}
	v.helper = p.Helper
	if err := v.node(n.Yes, 1); err != nil {
		return err
	}
	if v.calls == 0 {
		return fmt.Errorf("unused helper")
	}
	return nil
}

func (v *validator) visit(depth int) error {
	v.size++
	if depth > maxDepth {
		return fmt.Errorf("loop tree cyclic or deeper than %d", maxDepth)
	}
	if v.size > maxTreeSize {
		return fmt.Errorf("loop tree exceeds %d expanded nodes", maxTreeSize)
	}
	return nil
}

func (v *validator) node(n *Node, depth int) error {
	if n == nil {
		return fmt.Errorf("missing loop node")
	}
	if err := v.visit(depth); err != nil {
		return err
	}
	if n.Kind == "branch" {
		if n.A != nil || n.B != nil {
			return fmt.Errorf("unexpected value on branch")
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
		return fmt.Errorf("unexpected branch fields on loop leaf")
	}
	switch n.Kind {
	case "return":
		if n.B != nil {
			return fmt.Errorf("unexpected second return value")
		}
	case "next":
		if err := v.expr(n.B, "int", depth+1); err != nil {
			return err
		}
	default:
		return fmt.Errorf("unknown loop node kind")
	}
	return v.expr(n.A, "int", depth+1)
}

func (v *validator) expr(e *Expr, want string, depth int) error {
	if e == nil {
		return fmt.Errorf("missing %s expression", want)
	}
	if err := v.visit(depth); err != nil {
		return err
	}
	if e.Type != want {
		return fmt.Errorf("%.128s: expected %s expression, got %.16q", e.Pos, want, e.Type)
	}
	if e.Kind != "const" && e.Value != "" {
		return fmt.Errorf("unexpected literal on non-constant")
	}
	var typ, x, y string
	switch e.Kind {
	case "midpoint":
		if v.helper == nil || e.X == nil || e.X.Kind != "lo" || e.Y == nil || e.Y.Kind != "hi" {
			return fmt.Errorf("invalid helper call")
		}
		typ, x, y = "int", "int", "int"
		v.calls++
	case "lo", "hi", "len":
		typ = "int"
	case "key":
		typ = "uint64"
	case "const":
		typ = e.Type
		if typ != "int" && typ != "uint64" || len(e.Value) > 20 {
			return fmt.Errorf("invalid literal type or size")
		}
		n, err := strconv.ParseUint(e.Value, 10, 64)
		if err != nil || strconv.FormatUint(n, 10) != e.Value || (typ == "int" && n > maxIndex(v.bits)) {
			return fmt.Errorf("invalid %s literal %q", typ, e.Value)
		}
	case "read":
		typ, x = "uint64", "int"
	case "+", "-", "/":
		typ, x, y = "int", "int", "int"
		if e.Kind == "/" && (e.Y == nil || e.Y.Kind != "const" || e.Y.Value == "0") {
			return fmt.Errorf("division requires positive constant divisor")
		}
	case "<", "<=", ">", ">=", "==", "!=":
		if e.X == nil {
			return fmt.Errorf("missing left operand")
		}
		typ, x, y = "bool", e.X.Type, e.X.Type
		if x != "int" && x != "uint64" {
			return fmt.Errorf("invalid comparison type")
		}
	default:
		return fmt.Errorf("unknown loop expression kind")
	}
	if typ != want {
		return fmt.Errorf("%s result must be %s", e.Kind, typ)
	}
	if x == "" && e.X != nil || y == "" && e.Y != nil {
		return fmt.Errorf("unexpected operand on %s", e.Kind)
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

func maxIndex(bits int) uint64 { return 1<<(bits-1) - 1 }
