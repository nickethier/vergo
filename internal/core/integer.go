package core

import (
	"encoding/hex"
	"fmt"
	"slices"
	"strconv"
	"strings"
)

func mixedUnit(p *Program) bool {
	for _, ts := range [][]string{p.Inputs, p.Results, p.Slots} {
		for _, t := range ts {
			if t == "uint" || t == "uint32" {
				return true
			}
		}
	}
	return visitExpressions(p, func(e *Expr) bool {
		return e.Op == "byte-table" || e.Type == "uint32" || p.Writable && e.Op == "convert" && e.Type == "uint" || uintArithmetic(e)
	})
}

// uintArithmetic reports an operation on uint that only the mixed layout can
// render, such as the shift counts in bits.RotateLeft64. A right shift does not
// count, because older layouts render int(uint(a+b)>>n) as a midpoint.
func uintArithmetic(e *Expr) bool {
	switch e.Op {
	case "+", "-", "*", "/", "%", "&", "|", "^", "&^", "<<":
		return e.Type == "uint"
	}
	return false
}

func mixedGraph(p *Program) bool {
	if mixedUnit(p) {
		return true
	}
	for _, child := range p.Callees {
		if mixedGraph(child) {
			return true
		}
	}
	return false
}

// integerDomain describes a canonical Go integer on a 32- or 64-bit target.
// A zero width means the type or target is unknown. Aliases and named types
// are resolved by the frontend before reaching this boundary.
type integerDomain struct {
	width       int
	signed      bool
	targetSized bool
}

func goInteger(t string, bits int) integerDomain {
	if bits != 32 && bits != 64 {
		return integerDomain{}
	}
	switch t {
	case "int":
		return integerDomain{width: bits, signed: true, targetSized: true}
	case "uint", "uintptr":
		return integerDomain{width: bits, targetSized: true}
	case "int8", "uint8":
		return integerDomain{width: 8, signed: t == "int8"}
	case "int16", "uint16":
		return integerDomain{width: 16, signed: t == "int16"}
	case "int32", "uint32":
		return integerDomain{width: 32, signed: t == "int32"}
	case "int64", "uint64":
		return integerDomain{width: 64, signed: t == "int64"}
	}
	return integerDomain{}
}

func signedWidth(t string, bits int) int {
	if d := goInteger(t, bits); d.signed {
		return d.width
	}
	return 0
}

func unsignedWidth(t string, bits int) int {
	if d := goInteger(t, bits); !d.signed {
		return d.width
	}
	return 0
}

func (d integerDomain) fixedSigned() bool {
	return d.signed && !d.targetSized
}

func fixedSigned(t string) bool {
	// Fixed-width classification is independent of the target.
	return goInteger(t, 64).fixedSigned()
}

func integerConversion(src, dst string, bits int) bool {
	return goInteger(src, bits).width != 0 && goInteger(dst, bits).width != 0
}

func modulus(width int) string {
	if width == 64 {
		return "18446744073709551616"
	}
	return strconv.FormatUint(uint64(1)<<width, 10)
}

func tableDefs(p *Program) (map[string]string, string) {
	names := make(map[string]string)
	var defs strings.Builder
	visitExpressions(p, func(e *Expr) bool {
		if e.Op == "byte-table" && names[e.Value] == "" {
			name := fmt.Sprintf("byteTable%d", len(names))
			names[e.Value] = name
			fmt.Fprintf(&defs, "def %s : List Nat := %s\n", name, byteTable(e))
		}
		return false
	})
	return names, defs.String()
}

// Visit a unit's distinct expressions in control-flow order. A true
// visitor result stops the traversal.
func visitExpressions(p *Program, visit func(*Expr) bool) bool {
	seen := make(map[*Expr]bool)
	var expr func(*Expr) bool
	expr = func(e *Expr) bool {
		if e == nil || seen[e] {
			return false
		}
		seen[e] = true
		if visit(e) {
			return true
		}
		for _, a := range e.Args {
			if expr(a) {
				return true
			}
		}
		return false
	}
	return visitRoots(p, expr)
}

// visitRoots visits the expressions that nodes hold, not their operands.
func visitRoots(p *Program, visit func(*Expr) bool) bool {
	var walk func(*Node) bool
	walk = func(n *Node) bool {
		if n == nil {
			return false
		}
		if visit(n.Cond) {
			return true
		}
		for _, es := range append([][]*Expr{n.Checks, n.Values}, n.OnFailure...) {
			if slices.ContainsFunc(es, visit) {
				return true
			}
		}
		return walk(n.Yes) || walk(n.No)
	}
	return walk(p.Entry) || walk(p.Step) || slices.ContainsFunc(p.Blocks, func(b Block) bool { return walk(b.Body) })
}

func byteTable(e *Expr) string {
	bs, _ := hex.DecodeString(e.Value) // Validated before rendering.
	ss := make([]string, len(bs))
	for i, b := range bs {
		ss[i] = strconv.Itoa(int(b))
	}
	return "([" + strings.Join(ss, ",") + "] : List Nat)"
}

// A small nonnegative bound makes some otherwise checked operations total.
// The bound is inferred from the IR, including all return paths of callees.
func smallBound(p *Program, e *Expr) (uint64, bool) {
	if e.Type != "int" {
		return 0, false
	}
	switch e.Op {
	case "const":
		n, err := strconv.ParseUint(e.Value, 10, 31)
		return n, err == nil
	case "convert":
		if e.Args[0].Type == "uint8" {
			return 255, true
		}
	case "+":
		a, ok := smallBound(p, e.Args[0])
		b, ok2 := smallBound(p, e.Args[1])
		return a + b, ok && ok2 && a+b < 1<<31
	case "call":
		if e.ID == selfCallee {
			return 0, false
		}
		child := p.Callees[e.ID]
		var bound func(*Node) (uint64, bool)
		bound = func(n *Node) (uint64, bool) {
			switch n.Kind {
			case "return":
				return smallBound(child, n.Values[0])
			case "branch":
				a, ok := bound(n.Yes)
				b, ok2 := bound(n.No)
				return max(a, b), ok && ok2
			}
			return 0, false
		}
		if child.Step == nil {
			return bound(child.Entry)
		}
	}
	return 0, false
}

func (v *view) integerTerm(e *Expr) string {
	x := v.term(e.Args[0])
	if e.Op == "convert" {
		if e.Type == "int" {
			if e.Args[0].Type == "uint8" {
				return par("Int.ofNat " + x)
			}
			m, h := modulus(v.p.Bits), modulus(v.p.Bits-1)
			return fmt.Sprintf("(Vergo.signedWord %s %s %s)", x, m, h)
		}
		m := modulus(unsignedWidth(e.Type, v.p.Bits))
		if e.Args[0].Type == "int" {
			return fmt.Sprintf("((%s %% %s : Int).toNat)", x, m)
		}
		return par(x + " % " + m)
	}
	if e.Op == "byte-table" {
		if v.machine {
			return fmt.Sprintf("(BitVec.ofNat 8 ((%s[%s.toNat]?).getD 0))", v.tables[e.Value], x)
		}
		return fmt.Sprintf("((%s[%s]?).getD 0)", v.tables[e.Value], x)
	}
	y := v.term(e.Args[1])
	if e.Type == "int" {
		switch e.Op {
		case "/":
			return par("Int.tdiv " + x + " " + y)
		case "%":
			return par("Int.tmod " + x + " " + y)
		case "*":
			return par(x + " * " + y)
		}
	}
	w := unsignedWidth(e.Type, v.p.Bits)
	m := modulus(w)
	switch e.Op {
	case "&":
		return par(x + " &&& " + y)
	case "|":
		return par(x + " ||| " + y)
	case "^":
		return par(x + " ^^^ " + y)
	case "<<", ">>":
		if e.Args[1].Type == "int" {
			y += ".toNat"
		}
		if e.Op == ">>" {
			return par(par(x+" : Nat") + " >>> " + y)
		}
		return fmt.Sprintf("(if %s < %d then ((%s : Nat) <<< %s) %% %s else 0)", y, w, x, y, m)
	case "-":
		return fmt.Sprintf("((%s + %s - %s) %% %s)", x, m, y, m)
	default:
		return fmt.Sprintf("((%s %s %s) %% %s)", x, e.Op, y, m)
	}
}

// IntegerLayout reports the canonical scalar layout used by the IR.
// A zero width indicates an unsupported type or target.
func IntegerLayout(t string, bits int) (width int, signed bool) {
	d := goInteger(t, bits)
	return d.width, d.signed
}
