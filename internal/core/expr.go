package core

import (
	"fmt"
	"strings"
)

func par(s string) string { return "(" + s + ")" }
func (v *view) relation(e *Expr) string {
	op := map[string]string{"==": "=", "!=": "≠", "<": "<", ">": ">", "<=": "≤", ">=": "≥"}[e.Op]
	if op == "" {
		return v.term(e)
	}
	return v.term(e.Args[0]) + " " + op + " " + v.term(e.Args[1])
}
func (v *view) term(e *Expr) string {
	if v.quote && e.Op != "const" && e.Op != "arg" && e.Op != "slot" {
		return par("Vergo.value " + v.expression(e))
	}
	switch e.Op {
	case "const":
		if strings.HasPrefix(e.Value, "-") {
			return par(e.Value)
		}
		return e.Value
	case "slot":
		return v.slots[e.ID]
	case "arg":
		if v.mode == "scan" && e.Type == "uint64" {
			return "key"
		}
		if v.mode == "scalar" && e.Type == "bool" {
			return "(decide (" + v.names[e.ID] + " = 1))"
		}
		return v.names[e.ID]
	case "struct":
		return par("Pool.mk " + v.term(e.Args[0]) + " " + v.term(e.Args[1]))
	case "field":
		return v.term(e.Args[0]) + []string{".a", ".b"}[e.ID]
	case "extract":
		return v.term(e.Args[0]) + []string{".1", ".2"}[e.ID]
	case "call":
		ns := v.callee[e.ID]
		if ns == "Mid" || ns == "Child" {
			return "bound"
		}
		var f string
		switch ns {
		case "Cmp", "Transfer":
			f = ns + ".implementation"
		case "Predicate":
			f = "unary"
			if v.mode == "binary" {
				f = "isNaN"
			}
		}
		for _, a := range e.Args {
			f += " " + v.term(a)
		}
		return par(f)
	case "==", "!=", "<", "<=", ">", ">=":
		return par("decide " + par(v.relation(e)))
	case "convert":
		return v.shift(e)
	}
	x := v.term(e.Args[0])
	switch e.Op {
	case "len":
		if v.mode == "signed" {
			return par(x + ".length : Int")
		}
		return x + ".length"
	case "!":
		return par("!" + x)
	}
	y := v.term(e.Args[1])
	if e.Op == "read" {
		if v.mode == "signed" {
			y += ".toNat"
		}
		return "((" + x + "[" + y + "]?).getD 0)"
	}
	if e.Op == "min" || e.Op == "max" {
		return par(e.Op + " " + x + " " + y)
	}
	if v.mode == "add64" {
		op := map[string]string{"+": "+", "-": "-", "&": "&&&", "|": "|||", "^": "^^^", "<<": "<<<", ">>": ">>>"}[e.Op]
		if e.Op == "&^" {
			return par(x + " &&& (~~~" + y + ")")
		}
		if op == "" {
			v.reject("unsupported word operation")
		}
		if e.Op == "<<" || e.Op == ">>" {
			if e.Args[1].Op != "const" {
				v.reject("expected a constant shift")
			}
			y = par(y + " : Nat")
		}
		return par(x + " " + op + " " + y)
	}
	switch e.Op {
	case "+", "-", "/", "%", "*":
	default:
		v.reject("unsupported arithmetic " + e.Op)
	}
	if e.Type == "int" {
		if e.Op != "+" && e.Op != "-" && e.Op != "/" {
			v.reject("unsupported int arithmetic")
		}
		if v.mode == "signed" && e.Op != "+" && !(e.Op == "-" && e.Args[1].Op == "const" && y == "1") {
			v.reject("unsupported signed arithmetic")
		}
		return par(x + " " + e.Op + " " + y)
	}
	if v.mode != "scalar" && v.mode != "byte-loop" && v.mode != "values" {
		v.reject("unsupported element arithmetic")
	}
	if e.Op == "/" || e.Op == "%" {
		return par(x + " " + e.Op + " " + y)
	}
	m := "18446744073709551616"
	if e.Type == "uint8" {
		m = "256"
	}
	if e.Op == "-" {
		if e.Type == "uint8" {
			return par(par(x+" + 256 - "+y) + " % 256")
		}
		return par("if " + y + " ≤ " + x + " then " + x + " - " + y + " else " + x + " + " + m + " - " + y)
	}
	s := par(x + " " + e.Op + " " + y)
	return par(s + " % " + m)
}

// Recognize the machine operation int(uint(a+b)>>n), independent of its
// surrounding graph. A positive shift makes the final cast exact.
func wordSum(e *Expr) (*Expr, uint64, bool) {
	if e.Op != "convert" || e.Type != "int" {
		return nil, 0, false
	}
	s := e.Args[0]
	if s.Op != ">>" || s.Args[1].Op != "const" || s.Args[0].Op != "convert" || s.Args[0].Type != "uint" {
		return nil, 0, false
	}
	sum := s.Args[0].Args[0]
	if sum.Op != "+" || sum.Type != "int" {
		return nil, 0, false
	}
	var n uint64
	if _, err := fmt.Sscan(s.Args[1].Value, &n); err != nil || n == 0 || n >= 64 {
		return nil, 0, false
	}
	return sum, n, true
}
func (v *view) shift(e *Expr) string {
	sum, n, ok := wordSum(e)
	if !ok || n >= uint64(v.p.Bits) || v.mode != "binary" {
		v.reject("unsupported integer conversion")
		return "0"
	}
	if v.mid != nil && v.mid != e {
		v.reject("multiple distinct word shifts")
	}
	v.mid, v.wrapped = e, sum
	x, y := v.term(sum.Args[0]), v.term(sum.Args[1])
	return par("midpoint " + x + " " + y)
}
