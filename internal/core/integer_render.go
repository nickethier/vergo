package core

import (
	"fmt"
	"strings"
)

// Only legacy index proofs require overflow guards instead of wrapping.
// Their natural-number midpoint adapter is handled by shift.
func (v *view) wrapInt() bool {
	return v.p.genericLoop() || v.signed && v.p.Step == nil && !acyclicSignedSlice(v.p)
}

// Retain the established Lean primitives for operations already covered by
// published proofs. Both translations below implement the remaining cases
// independently, using the operand domains from the plan.
func (v *view) typedInteger(e *Expr) bool {
	switch e.Op {
	case "min", "max":
		return strings.HasPrefix(v.leanType(e.Type), "BitVec ")
	case "convert":
		src := e.Args[0].Type
		if signedWidth(src, v.p.Bits) > 0 && signedWidth(e.Type, v.p.Bits) >= signedWidth(src, v.p.Bits) {
			return false
		}
		if fixedSigned(src) || fixedSigned(e.Type) || src == "uint16" || e.Type == "uint16" {
			return true
		}
		if v.mixed || v.machine {
			return false
		}
		_, _, mid := wordSum(e)
		return !mid || v.signed
	case "<<", ">>":
		rhs := e.Args[1]
		if rhs.Type == "uint16" || fixedSigned(rhs.Type) || fixedSigned(e.Type) || e.Type == "uint16" {
			return true
		}
		if v.machine {
			return false
		}
		if e.Type == "int" {
			return true
		}
		if v.words && e.Type == "uint64" && rhs.Op == "const" && !signedShiftCheck(e) {
			return false
		}
		if v.mixed && rhs.Op == "const" && !signedShiftCheck(e) {
			return false
		}
		if v.mixed && rhs.Type == "int" {
			_, safe := smallBound(v.p, rhs)
			return !safe
		}
		return true
	case "+", "-", "*", "/", "%", "&", "|", "^", "&^", "complement":
		if fixedSigned(e.Type) || e.Type == "uint16" || e.Type == "uintptr" {
			return true
		}
		if e.Type == "int" {
			if v.machine && (e.Op == "+" || e.Op == "-" || e.Op == "*" || e.Op == "&") {
				return false
			}
			if v.wrapInt() {
				if v.mixed && e.Op == "+" {
					_, safe := smallBound(v.p, e)
					return !safe
				}
				return true
			}
			return v.signed && (e.Op == "%" || strings.ContainsAny(e.Op, "&|^") || e.Op == "complement")
		}
		if v.machine || v.words && e.Type == "uint64" {
			return e.Op == "/" || e.Op == "%"
		}
		if e.Op == "&^" || e.Op == "complement" {
			return true
		}
		if v.mixed {
			return e.Op == "/" || e.Op == "%" || e.Op == "-" && v.p.Step == nil
		}
		return e.Op == "&" || e.Op == "|" || e.Op == "^"
	}
	return false
}

func (v *view) typedTerm(e *Expr) string {
	d := goInteger(e.Type, v.p.Bits)
	x := v.term(e.Args[0])
	t := v.leanType(e.Type)
	project := func(bits string) string {
		switch t {
		case "Int":
			return bits + ".toInt"
		case "Nat":
			return bits + ".toNat"
		}
		return bits
	}
	bits := func(a string) string {
		switch t {
		case "Int":
			return fmt.Sprintf("(BitVec.ofInt %d %s)", d.width, a)
		case "Nat":
			return fmt.Sprintf("(BitVec.ofNat %d %s)", d.width, a)
		}
		return a
	}
	switch e.Op {
	case "convert":
		switch v.leanType(e.Args[0].Type) {
		case "Int":
			return project(fmt.Sprintf("(BitVec.ofInt %d %s)", d.width, x))
		case "Nat":
		default:
			x += ".toNat"
		}
		return project(fmt.Sprintf("(BitVec.ofNat %d %s)", d.width, x))
	case "complement":
		return project(par("~~~" + bits(x)))
	}
	y := v.term(e.Args[1])
	switch e.Op {
	case "min":
		return branch(x+" ≤ "+y, x, y)
	case "max":
		return branch(x+" ≤ "+y, y, x)
	case "<<", ">>":
		if v.leanType(e.Args[1].Type) != "Nat" {
			y = par(y+" : "+v.leanType(e.Args[1].Type)) + ".toNat"
		}
		n := fmt.Sprintf("(min %s %d : Nat)", y, d.width)
		if e.Op == "<<" {
			return project(par(bits(x) + " <<< " + n))
		}
		return par(par(x+" : "+t) + " >>> " + n)
	case "&^":
		return project(par(bits(x) + " &&& (~~~" + bits(y) + ")"))
	case "&", "|", "^":
		if t == "Nat" {
			return par(x + " " + strings.Repeat(e.Op, 3) + " " + y)
		}
		return project(par(bits(x) + " " + strings.Repeat(e.Op, 3) + " " + bits(y)))
	case "/", "%":
		if d.signed {
			fn := "Int.tdiv"
			if e.Op == "%" {
				fn = "Int.tmod"
			}
			return project(bits(par(fn + " " + x + " " + y)))
		}
		return par(x + " " + e.Op + " " + y)
	}
	raw := par(x + " " + e.Op + " " + y)
	if t == "Nat" && e.Op != "-" {
		return par(raw + " % " + modulus(d.width))
	}
	if t == "Nat" {
		return project(par(bits(x) + " - " + bits(y)))
	}
	return project(bits(raw))
}
