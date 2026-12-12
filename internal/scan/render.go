package scan

import (
	"fmt"
	"strings"
)

// Render emits a functional model and an independently quoted certificate.
// For a caller, place the rendered callee in namespace Child first.
func Render(p *Program) (model, cert string, err error) {
	if err := Validate(p); err != nil {
		return "", "", err
	}
	model = fmt.Sprintf(modelSource, uint64(1)<<(p.Bits-1), renderNode(p.Step), renderNode(p.Entry))
	return model, certificate(p), nil
}

// Build the checks evaluated at this node only. A guard in a later branch
// must not invalidate an early return that bypasses the partial operation.
func renderNode(n *Node) string {
	if n == nil {
		return ".invalid"
	}
	var guards []string
	var term func(*Expr) string
	term = func(e *Expr) string {
		if e == nil {
			return "0"
		}
		switch e.Kind {
		case "i", "acc", "key":
			return e.Kind
		case "call":
			return "v"
		case "const":
			switch e.Value {
			case "true":
				return "1"
			case "false":
				return "0"
			case "-1":
				return "(-1)"
			}
			return e.Value
		case "len":
			return []string{"xs", "ys"}[e.Arg] + ".length"
		case "read":
			s := []string{"xs", "ys"}[e.Arg]
			i := term(e.X)
			guards = append(guards, i+" < "+s+".length")
			return "((" + s + "[" + i + "]?).getD 0)"
		}
		x, y := term(e.X), term(e.Y)
		switch e.Kind {
		case "+":
			sum := "(" + x + " + " + y + ")"
			guards = append(guards, sum+" < indexLimit")
			return sum
		case "min", "max":
			return "(" + e.Kind + " " + x + " " + y + ")"
		}
		op := map[string]string{"==": "=", "!=": "≠", "<": "<", "<=": "≤", ">": ">", ">=": "≥"}[e.Kind]
		return x + " " + op + " " + y
	}
	var body string
	switch n.Kind {
	case "panic":
		return ".panic"
	case "branch":
		body = "(if " + term(n.Cond) + " then " + renderNode(n.Yes) + " else " + renderNode(n.No) + ")"
	case "next":
		body = "(.next " + term(n.I) + " " + term(n.Acc) + ")"
	case "return":
		v := term(n.Value)
		if n.Value.Type == "bool" && n.Value.Kind != "const" {
			v = "(if " + v + " then 1 else 0)"
		}
		if n.Value.Type != "bool" && n.Value.Kind != "const" {
			v = "(Int.ofNat " + v + ")"
		}
		body = "(.done " + v + ")"
		if n.Value.X != nil && n.Value.X.Kind == "call" {
			body = "(match Child.implementation xs ys key with\n  | .done v => " + body + "\n  | .panic => .panic\n  | .exhausted => .exhausted\n  | _ => .invalid)"
		}
	}
	if len(guards) > 0 {
		body = "(if " + strings.Join(guards, " ∧ ") + " then " + body + " else .invalid)"
	}
	return body
}

const modelSource = `import Std

def indexLimit : Nat := %d

inductive Step where
  | next (i acc : Nat)
  | done (v : Int)
  | panic
  | invalid
  | exhausted
  deriving DecidableEq, Repr

set_option linter.unusedVariables false in
def step (xs ys : List Nat) (key i acc : Nat) : Step :=
  %s

set_option linter.unusedVariables false in
def entry (xs ys : List Nat) (key : Nat) : Step :=
  %s

def run (xs ys : List Nat) (key : Nat) : Nat → Nat → Nat → Step
  | 0, _, _ => .exhausted
  | f+1, i, acc =>
    match step xs ys key i acc with
    | .next j a => run xs ys key f j a
    | x => x

def implementation (xs ys : List Nat) (key : Nat) : Step :=
  match entry xs ys key with
  | .next i a => run xs ys key (xs.length+1) i a
  | x => x
`
