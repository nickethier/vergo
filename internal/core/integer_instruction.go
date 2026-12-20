package core

import (
	_ "embed"
	"fmt"
	"strings"
)

//go:embed Integer.lean
var integerSupport string

// Every eligible scalar leaf uses the same instruction family, whether
// rendered alone or under a caller. Keep the existing proof domains.
func (v *view) usesIntegerInstructions() bool {
	return !v.machine && !v.checkedIndices && v.summary.ScalarOnly && len(v.p.Callees) == 0 &&
		(v.encoding == directResult || v.encoding == panicResult) && visitExpressions(v.p, integerInstruction)
}

func integerInstruction(e *Expr) bool {
	switch e.Op {
	case "convert", "+", "/", "%", "<<", ">>":
		return true
	}
	return false
}

// The Go domain fixes the sign and width. Only the carrier (Nat or
// BitVec for unsigned inputs) comes from the checked interface.
func (v *view) integerDomain(t semanticType) string {
	tag := "unsigned"
	if t.signed {
		tag = "signed"
	} else if strings.HasPrefix(v.leanType(t.id), "BitVec ") {
		tag = "bits"
	}
	return fmt.Sprintf("(.%s %d)", tag, t.width)
}

// Quote from the validated operation before consulting any executable
// arithmetic selector. Each instruction denotes a closed interpreter
// operation, never a lambda containing executable arithmetic.
func (v *view) quoteInteger(e *Expr) string {
	op := v.p.operation(e)
	left := op.operand(0).semanticType
	d := v.integerDomain(op.result)
	x := v.expression(e.Args[0])
	if e.Op == "convert" {
		mode := "truncate"
		if v.mixed && !left.fixedSigned() && !op.result.fixedSigned() && left.id != "uint16" && e.Type != "uint16" {
			mode = "modular"
		}
		return fmt.Sprintf("(.unary (Vergo.Integer.convert .%s %s %s) %s)", mode, v.integerDomain(left), d, x)
	}
	right := op.operand(1).semanticType
	rhs := e.Args[1]
	var instr string
	switch e.Op {
	case "+":
		instr = "arithmetic .add"
		if left.signed && rhs.Op == "const" {
			instr = "arithmetic .addLiteral"
		}
		if left.id == "int" && v.mixed {
			if _, ok := smallBound(v.p, e); ok {
				instr = "arithmetic .addBounded"
			}
		}
	case "/":
		instr = "arithmetic .divide"
	case "%":
		instr = "arithmetic .remainder"
	case "<<", ">>":
		direction := "left"
		if e.Op == ">>" {
			direction = "right"
		}
		// Legacy unsigned shifts with static counts use natural arithmetic.
		_, small := smallBound(v.p, rhs)
		literal := rhs.Op == "const" && !strings.HasPrefix(rhs.Value, "-")
		if !left.signed && left.id != "uint16" && right.id != "uint16" && !right.fixedSigned() &&
			(v.mixed && (small || literal) || v.words && left.id == "uint64" && literal) {
			direction += "Small"
		}
		instr = "shift ." + direction + " " + v.integerDomain(right)
	}
	return fmt.Sprintf("(.binary (Vergo.Integer.%s %s) %s %s)", instr, d, x, v.expression(rhs))
}

// Retain fault sites even if no instruction consumes the resulting value.
func (v *view) integerGuard(e *Expr) string {
	rhs := e.Args[1]
	t := v.p.operation(e).operand(1).semanticType
	switch e.Op {
	case "/", "%":
		if rhs.Op != "const" || rhs.Value == "0" {
			return "Vergo.Integer.divisor " + v.integerDomain(t) + " " + v.quotedTerm(rhs)
		}
	case "<<", ">>":
		if t.signed && (rhs.Op != "const" || strings.HasPrefix(rhs.Value, "-")) {
			return fmt.Sprintf("Vergo.Integer.shiftCount %d %s", t.width, v.quotedTerm(rhs))
		}
	}
	return ""
}
