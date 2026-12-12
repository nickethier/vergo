package scan

import (
	_ "embed"
	"fmt"
)

//go:embed scan.lean
var interpreter string

// Construct syntax independently of the functional renderer. A caller
// consumes the interpreted child, so the resulting proof must establish
// agreement across the call boundary as well.
func certificate(p *Program) string {
	callee, proof := ".invalid", ""
	if p.Callee != nil {
		callee = `match Child.ScanIR.start xs ys key with
  | .done v => .done v
  | .panic => .panic
  | .exhausted => .exhausted
  | _ => .invalid`
		proof = `  rw [entry, Child.scan_validated.2.2.2]
  cases h : Child.ScanIR.start xs ys k <;>
    simp [exec, pre, invoke, h, testCall]
`
	} else {
		proof = `  simp [entry, pre, exec, choose, safe, val, input, limit, indexLimit, and_assoc, apply_ite Step.done]
`
	}
	return fmt.Sprintf(interpreter, uint64(1)<<(p.Bits-1), callee, quoteNode(p.Entry), quoteNode(p.Step), proof)
}

func quoteExpr(e *Expr) string {
	if e == nil {
		return "(.lit 0)"
	}
	switch e.Kind {
	case "i", "key", "acc":
		return "." + e.Kind
	case "const":
		return "(.lit " + e.Value + ")"
	case "len":
		return fmt.Sprintf("(.size %d)", e.Arg)
	case "read":
		return fmt.Sprintf("(.read %d %s)", e.Arg, quoteExpr(e.X))
	}
	op := map[string]string{"+": "add", "min": "lower", "max": "upper"}[e.Kind]
	return "(." + op + " " + quoteExpr(e.X) + " " + quoteExpr(e.Y) + ")"
}

func quoteNode(n *Node) string {
	if n == nil {
		return ".invalid"
	}
	switch n.Kind {
	case "panic":
		return ".panic"
	case "next":
		return "(.next " + quoteExpr(n.I) + " " + quoteExpr(n.Acc) + ")"
	case "return":
		if n.Value.Kind == "const" {
			switch n.Value.Value {
			case "true":
				return "(.constant 1)"
			case "false":
				return "(.constant 0)"
			default:
				return "(.constant (" + n.Value.Value + "))"
			}
		}
		if n.Value.Type != "bool" {
			return "(.done " + quoteExpr(n.Value) + ")"
		}
	}
	e := n.Cond
	if n.Kind == "return" {
		e = n.Value
	}
	rel := map[string]string{"==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge"}[e.Kind]
	if e.X.Kind == "call" {
		return fmt.Sprintf("(.call .%s %s)", rel, e.Y.Value)
	}
	yes, no := "(.constant 1)", "(.constant 0)"
	if n.Kind == "branch" {
		yes, no = quoteNode(n.Yes), quoteNode(n.No)
	}
	return fmt.Sprintf("(.branch .%s %s %s %s %s)", rel, quoteExpr(e.X), quoteExpr(e.Y), yes, no)
}
