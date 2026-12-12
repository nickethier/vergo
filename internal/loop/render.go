package loop

import (
	"fmt"
	"strings"
)

// Render emits the validated expression tree, with guards local to the block
// that computes each partial expression. Invalid arithmetic and bad reads
// never produce a successful result, even if the comparison ignores the value.
func Render(p *Program) (string, error) {
	return renderLoop(p, "")
}

// RenderWithHelper includes an independent proof of the extracted helper's
// midpoint contract. The caller can use it after establishing its preconditions.
// Pass an indented proof body returned by check.Tactics.
func RenderWithHelper(p *Program, tactics string) (string, error) {
	if p == nil || p.Helper == nil || strings.TrimSpace(tactics) == "" {
		return "", fmt.Errorf("expected a helper and a nonempty helper proof")
	}
	return renderLoop(p, tactics)
}

func renderLoop(p *Program, tactics string) (string, error) {
	if err := Validate(p); err != nil {
		return "", err
	}
	limit := fmt.Sprint(uint64(1) << (p.Bits - 1))
	makeExpr := func(guards *[]string) func(*Expr) string {
		var expr func(*Expr) string
		expr = func(e *Expr) string {
			switch e.Kind {
			case "lo", "hi", "key":
				return e.Kind
			case "len":
				return "xs.length"
			case "const":
				return e.Value
			case "midpoint":
				return "pivot"
			case "read":
				x := expr(e.X)
				*guards = append(*guards, x+" < xs.length")
				return "((xs[" + x + "]?).getD 0)"
			}
			a, b := expr(e.X), expr(e.Y)
			op := e.Kind
			switch op {
			case "==":
				op = "="
			case "!=":
				op = "≠"
			case "<=":
				op = "≤"
			case ">=":
				op = "≥"
			}
			term := "(" + a + " " + op + " " + b + ")"
			switch op {
			case "-":
				*guards = append(*guards, b+" ≤ "+a)
			case "+":
				*guards = append(*guards, term+" < indexLimit")
			}
			return term
		}
		return expr
	}
	var helper string
	if p.Helper != nil {
		var guards []string
		rhs := makeExpr(&guards)(p.Helper.Body)
		helper = "set_option linter.unusedVariables false in\ndef midpoint (lo hi : Nat) : Option Nat :=\n  "
		if len(guards) > 0 {
			helper += "if " + strings.Join(guards, " ∧ ") + " then some " + rhs + " else none\n\n"
		} else {
			helper += "some " + rhs + "\n\n"
		}
		if tactics != "" {
			helper += midpointContract + tactics + "\n\n"
		}
	}
	var node func(*Node, string) string
	node = func(n *Node, indent string) string {
		var guards []string
		expr := makeExpr(&guards)
		var result string
		switch n.Kind {
		case "branch":
			cond := expr(n.Cond)
			branchIndent := indent
			if len(guards) > 0 {
				branchIndent += "  "
			}
			sub := branchIndent + "  "
			var yes string
			if p.Helper != nil && n == p.Step {
				yes = "(match midpoint lo hi with\n" + sub + "| none => .invalid\n" + sub + "| some pivot =>\n" + sub + "  " + node(n.Yes, sub+"  ") + ")"
			} else {
				yes = node(n.Yes, sub)
			}
			result = "(if " + cond + " then\n" + sub + yes + "\n" + branchIndent + "else\n" + sub + node(n.No, sub) + ")"
		case "return":
			result = "(.done " + expr(n.A) + ")"
		case "next":
			result = "(.next " + expr(n.A) + " " + expr(n.B) + ")"
		}
		if len(guards) > 0 {
			return "(if " + strings.Join(guards, " ∧ ") + " then\n" + indent + "  " + result + "\n" + indent + "else .invalid)"
		}
		return result
	}
	return fmt.Sprintf(header, limit, helper) + node(p.Step, "  ") + runner, nil
}

const header = `import Std

def indexLimit : Nat := %s

inductive Step where
  | next (l h : Nat)
  | done (r : Nat)
  | invalid
  deriving DecidableEq, Repr

%sset_option linter.unusedVariables false in
def step (xs : List Nat) (key lo hi : Nat) : Step :=
  `
const runner = `

def initial (xs : List Nat) : Nat × Nat := (0, xs.length)
def run (xs : List Nat) (key : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, lo, hi =>
    match step xs key lo hi with
    | .done i => some i
    | .next l h => run xs key fuel l h
    | .invalid => none

def implementation (xs : List Nat) (key : Nat) : Option Nat :=
  run xs key (xs.length+1) (initial xs).1 (initial xs).2
`

const midpointContract = `theorem midpoint_summary (lo hi : Nat) (hl : lo ≤ hi) (hh : hi < indexLimit) :
    midpoint lo hi = some (lo + (hi-lo)/2) := by
  `
