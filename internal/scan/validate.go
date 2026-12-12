package scan

import (
	"fmt"
	"slices"
	"strconv"
)

// Validate checks both arms, including unreachable code, before the program
// can be interpreted or emitted. Arithmetic and read safety are dynamic.
func Validate(p *Program) error {
	if p == nil || (p.Bits != 32 && p.Bits != 64) {
		return fmt.Errorf("missing scan or invalid int width")
	}
	if len(p.Inputs) < 1 || len(p.Inputs) > 2 || p.Inputs[0] != "[]uint64" ||
		(len(p.Inputs) == 2 && p.Inputs[1] != "[]uint64" && p.Inputs[1] != "uint64") {
		return fmt.Errorf("invalid scan inputs")
	}
	if p.Result != "int" && p.Result != "bool" && p.Result != "uint64" {
		return fmt.Errorf("invalid scan result")
	}
	v := validator{p: p}
	if q := p.Callee; q != nil {
		if q.Callee != nil || q.Package != p.Package || q.Bits != p.Bits || !slices.Equal(p.Inputs, q.Inputs) || q.Result != "int" || p.Result != "bool" || p.Step != nil {
			return fmt.Errorf("expected one same-package index call on unchanged arguments")
		}
		if err := Validate(q); err != nil {
			return fmt.Errorf("callee: %w", err)
		}
		if p.Entry == nil || p.Entry.Kind != "return" || p.Entry.Value == nil || p.Entry.Value.X == nil || p.Entry.Value.X.Kind != "call" || p.Entry.Value.Y == nil || p.Entry.Value.Y.Kind != "const" {
			return fmt.Errorf("expected comparison of call with an integer constant")
		}
		v.call = p.Entry.Value.X
	} else if p.Step == nil {
		return fmt.Errorf("missing scan step")
	}
	if err := v.node(p.Entry, 0); err != nil {
		return fmt.Errorf("entry: %w", err)
	}
	if p.Step != nil {
		if !v.enters {
			return fmt.Errorf("no entry edge to loop")
		}
		v.loop = true
		if err := v.node(p.Step, 0); err != nil {
			return fmt.Errorf("step: %w", err)
		}
	}
	return nil
}

type validator struct {
	p            *Program
	loop, enters bool
	count        int
	call         *Expr
}

func (v *validator) visit(depth int) error {
	v.count++
	if depth > 128 || v.count > 4096 {
		return fmt.Errorf("scan exceeds depth or expanded size limit")
	}
	return nil
}
func (v *validator) node(n *Node, d int) error {
	if n == nil {
		return fmt.Errorf("missing node")
	}
	if err := v.visit(d); err != nil {
		return err
	}
	if n.Kind != "branch" && (n.Cond != nil || n.Yes != nil || n.No != nil) ||
		n.Kind != "next" && (n.I != nil || n.Acc != nil) || n.Kind != "return" && n.Value != nil {
		return fmt.Errorf("unexpected fields on %s", n.Kind)
	}
	switch n.Kind {
	case "branch":
		if n.Cond == nil || n.Cond.Kind == "const" {
			return fmt.Errorf("expected comparison")
		}
		if err := v.expr(n.Cond, "bool", d+1, false); err != nil {
			return err
		}
		if err := v.node(n.Yes, d+1); err != nil {
			return err
		}
		return v.node(n.No, d+1)
	case "panic":
		return nil
	case "return":
		return v.expr(n.Value, v.p.Result, d+1, true)
	case "next":
		v.enters = true
		if err := v.expr(n.I, "int", d+1, false); err != nil {
			return err
		}
		if n.Acc != nil {
			return v.expr(n.Acc, "uint64", d+1, false)
		}
		return nil
	}
	return fmt.Errorf("unknown node %q", n.Kind)
}
func (v *validator) expr(e *Expr, want string, d int, result bool) error {
	if e == nil || e.Type != want {
		return fmt.Errorf("expected %s expression", want)
	}
	if err := v.visit(d); err != nil {
		return err
	}
	if e.Kind != "const" && e.Value != "" {
		return fmt.Errorf("unexpected literal")
	}
	var typ, x, y string
	switch e.Kind {
	case "const":
		typ = want
		if want == "bool" {
			if e.Value != "true" && e.Value != "false" {
				return fmt.Errorf("invalid boolean")
			}
		} else if !(result && want == "int" && e.Value == "-1") {
			bits := 64
			if want == "int" {
				bits = v.p.Bits - 1
			}
			n, err := strconv.ParseUint(e.Value, 10, bits)
			if err != nil || strconv.FormatUint(n, 10) != e.Value {
				return fmt.Errorf("invalid %s literal", want)
			}
		}
	case "i", "acc":
		if !v.loop {
			return fmt.Errorf("loop slot in entry")
		}
		typ = "int"
		if e.Kind == "acc" {
			typ = "uint64"
		}
	case "key", "read", "len":
		arg := "[]uint64"
		typ = "uint64"
		if e.Kind == "key" {
			arg = "uint64"
		}
		if e.Kind == "len" {
			typ = "int"
		}
		if e.Kind == "read" {
			x = "int"
		}
		if e.Arg < 0 || e.Arg >= len(v.p.Inputs) || v.p.Inputs[e.Arg] != arg {
			return fmt.Errorf("invalid %s argument %d", e.Kind, e.Arg)
		}
	case "call":
		if e != v.call {
			return fmt.Errorf("unbound call")
		}
		typ = "int"
	case "+":
		typ, x, y = "int", "int", "int"
	case "min", "max":
		typ, x, y = "uint64", "uint64", "uint64"
	case "==", "!=", "<", "<=", ">", ">=":
		if e.X == nil || (e.X.Type != "int" && e.X.Type != "uint64") {
			return fmt.Errorf("expected numeric comparison")
		}
		typ, x, y = "bool", e.X.Type, e.X.Type
	default:
		return fmt.Errorf("unknown expression %q", e.Kind)
	}
	if typ != want || (e.Arg != 0 && e.Kind != "key" && e.Kind != "len" && e.Kind != "read") || (x == "" && e.X != nil) || (y == "" && e.Y != nil) {
		return fmt.Errorf("invalid type or operands on %s", e.Kind)
	}
	if x != "" {
		if err := v.expr(e.X, x, d+1, false); err != nil {
			return err
		}
	}
	if y != "" {
		return v.expr(e.Y, y, d+1, false)
	}
	return nil
}
