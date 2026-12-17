package core

import "fmt"

// Build typed interpreter instructions directly from the checked IR. Do
// not copy an executable expression into the quotation.
func (v *view) typedExpression(e *Expr) string {
	a := e.Args[0]
	left := v.leanType(a.Type)
	out := v.leanType(e.Type)
	width := goInteger(e.Type, v.p.Bits).width
	cast := func(s string) string {
		if out == "Int" {
			return par(s) + ".toInt"
		}
		if out == "Nat" {
			return par(s) + ".toNat"
		}
		return par(s)
	}
	word := func(s string) string {
		if left == "Int" {
			return fmt.Sprintf("(BitVec.ofInt %d %s)", width, s)
		}
		if left == "Nat" {
			return fmt.Sprintf("(BitVec.ofNat %d %s)", width, s)
		}
		return s
	}
	x := v.expression(a)
	if len(e.Args) == 1 {
		body := ""
		if e.Op == "convert" {
			if left == "Int" || left == "Nat" {
				body = cast(word("a"))
			} else {
				body = cast(fmt.Sprintf("BitVec.ofNat %d a.toNat", width))
			}
		} else {
			body = cast("~~~" + word("a"))
		}
		return fmt.Sprintf("(.unary (fun a : %s => %s) %s)", left, body, x)
	}
	b := e.Args[1]
	right := v.leanType(b.Type)
	var body string
	switch e.Op {
	case "min":
		body = "if a ≤ b then a else b"
	case "max":
		body = "if a ≤ b then b else a"
	case "<<", ">>":
		count := "b"
		if right != "Nat" {
			count += ".toNat"
		}
		bounded := fmt.Sprintf("(min %s %d : Nat)", count, width)
		if e.Op == ">>" {
			body = "a >>> " + bounded
		} else {
			body = cast(word("a") + " <<< " + bounded)
		}
	case "&^":
		body = cast(word("a") + " &&& (~~~" + word("b") + ")")
	case "&", "|", "^":
		op := map[string]string{"&": " &&& ", "|": " ||| ", "^": " ^^^ "}[e.Op]
		if out == "Nat" {
			body = "a" + op + "b"
		} else {
			body = cast(word("a") + op + word("b"))
		}
	case "/", "%":
		body = "a " + e.Op + " b"
		if out == "Int" {
			op := map[string]string{"/": "Int.tdiv", "%": "Int.tmod"}[e.Op]
			body = cast(word("(" + op + " a b)"))
		}
	default:
		body = "a " + e.Op + " b"
		switch out {
		case "Int":
			// Keep the quoted operands in source order, but place a
			// literal first inside the pure primitive for kernel reduction.
			if e.Op == "+" && b.Op == "const" {
				body = "b + a"
			}
			body = cast(word(par(body)))
		case "Nat":
			if e.Op == "-" {
				body = cast(word("a") + " - " + word("b"))
			} else {
				body = par(body) + " % " + modulus(width)
			}
		}
	}
	return fmt.Sprintf("(.binary (fun (a : %s) (b : %s) => %s) %s %s)", left, right, body, x, v.expression(b))
}
