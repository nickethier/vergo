package core

import "fmt"

// expression quotes the typed operands independently of the executable
// arithmetic emitter. The Lean type checker enforces the input and output
// types of every primitive, including calls to earlier definitions.
func (v *view) expression(e *Expr) string {
	val := func(x string) string { return par(".val " + x) }
	un := func(f, x string) string { return par(".unary " + f + " " + x) }
	bin := func(f, x, y string) string { return par(".binary " + f + " " + x + " " + y) }
	switch e.Op {
	case "const", "slot", "arg":
		return val(v.term(e))
	case "struct":
		return bin("Pool.mk", v.expression(e.Args[0]), v.expression(e.Args[1]))
	case "field":
		return un([]string{"Pool.a", "Pool.b"}[e.ID], v.expression(e.Args[0]))
	case "extract":
		return un([]string{"Prod.fst", "Prod.snd"}[e.ID], v.expression(e.Args[0]))
	case "call":
		ns := v.callee[e.ID]
		if ns == "Child" || ns == "Mid" {
			return val("bound")
		}
		fn := ns + ".implementation"
		if v.mode == "values" {
			// Follow the callee's quotation all the way through a sequence.
			fn = ns + ".interpreted"
		}
		if len(e.Args) == 1 {
			return un(fn, v.expression(e.Args[0]))
		}
		return bin(fn, v.expression(e.Args[0]), v.expression(e.Args[1]))
	case "convert":
		sum, n, ok := wordSum(e)
		if !ok {
			v.reject("unsupported conversion")
			return val("0")
		}
		raw := bin("Nat.add", v.expression(sum.Args[0]), v.expression(sum.Args[1]))
		return bin("Vergo.shr", bin("Vergo.wrap", raw, val(fmt.Sprintf("(2^%d)", v.p.Bits))), val(fmt.Sprint(n)))
	}
	x := v.expression(e.Args[0])
	switch e.Op {
	case "!":
		return un("Bool.not", x)
	case "len":
		r := un("List.length", x)
		if v.mode == "signed" {
			return un("Int.ofNat", r)
		}
		return r
	}
	y := v.expression(e.Args[1])
	t := "Nat"
	switch {
	case e.Args[0].Type == "bool":
		t = "Bool"
	case v.mode == "add64":
		t = "BitVec 64"
	case e.Args[0].Type == "int" && v.mode == "signed":
		t = "Int"
	}
	op := map[string]string{"==": "=", "!=": "≠", "<": "<", ">": ">", "<=": "≤", ">=": "≥"}[e.Op]
	if op != "" {
		return bin("(fun a b : "+t+" => decide (a "+op+" b))", x, y)
	}
	if e.Op == "read" {
		if v.mode == "signed" {
			y = un("Int.toNat", y)
		}
		return bin("Vergo.read", x, y)
	}
	if e.Op == "min" || e.Op == "max" {
		return bin("("+e.Op+" (α := "+t+"))", x, y)
	}
	if e.Op == "&^" {
		return bin("Vergo.bitclear", x, y)
	}
	if v.mode == "add64" {
		op := map[string]string{"+": "+", "-": "-", "&": "&&&", "|": "|||", "^": "^^^", "<<": "<<<", ">>": ">>>"}[e.Op]
		right := t
		if op == "<<<" || op == ">>>" {
			right = "Nat"
		}
		return bin("(fun (a : BitVec 64) (b : "+right+") => a "+op+" b)", x, y)
	}
	if e.Type == "uint64" && e.Op == "-" {
		return bin("(fun a b => Vergo.sub a b 18446744073709551616)", x, y)
	}
	if e.Type == "uint8" && e.Op == "-" {
		x = bin("Nat.add", x, val("256"))
	}
	r := bin("(fun a b : "+t+" => a "+e.Op+" b)", x, y)
	if e.Type == "int" || e.Op == "/" || e.Op == "%" {
		return r
	}
	m := "18446744073709551616"
	if e.Type == "uint8" {
		m = "256"
	}
	return bin("Vergo.wrap", r, val(m))
}
