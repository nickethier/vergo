package ordercmp

import (
	_ "embed"
	"fmt"
)

//go:embed compare.lean
var interpreter string

func Spec(kind string) string {
	switch kind {
	case "less":
		return "\ndef Contract : Prop := ∀ x y : Nat, implementation x y = decide (x < y)\n"
	case "compare":
		return "\ndef Contract : Prop := ∀ x y : Nat, implementation x y = (if x < y then -1 else if x > y then 1 else 0)\n"
	}
	return ""
}

func Render(p *Program) (model, cert string, err error) {
	if err = Validate(p); err != nil {
		return "", "", err
	}
	typ, eval := "Bool", "evalB"
	if p.Result == "int" {
		typ, eval = "Int", "evalI"
	}
	predicate := p.Predicate
	if predicate == nil {
		predicate = &Expr{Op: "const", Value: "false"}
	}
	model = fmt.Sprintf(`import Std

set_option linter.unusedVariables false in
def unary (x : Nat) : Bool := %s

set_option linter.unusedVariables false in
def implementation (x y : Nat) : %s := %s
`, term(predicate), typ, term(p.Body))
	cert = fmt.Sprintf(interpreter, quote(predicate), typ, eval, quote(p.Body))
	return model, cert, nil
}

func term(e *Expr) string {
	switch e.Op {
	case "const":
		return "(" + e.Value + ")"
	case "arg":
		if e.Value == "0" {
			return "x"
		}
		return "y"
	case "call":
		return "(unary " + term(e.X) + ")"
	case "if":
		return "(if " + term(e.Cond) + " then " + term(e.X) + " else " + term(e.Y) + ")"
	}
	op := map[string]string{"==": "=", "!=": "≠", "<": "<", "<=": "≤", ">": ">", ">=": "≥"}[e.Op]
	return "(decide (" + term(e.X) + " " + op + " " + term(e.Y) + "))"
}

func quote(e *Expr) string {
	switch e.Op {
	case "const":
		return "(.lit (" + e.Value + "))"
	case "arg":
		return "(.arg " + e.Value + ")"
	case "call":
		return "(.call " + quote(e.X) + ")"
	case "if":
		return "(.branch " + quote(e.Cond) + " " + quote(e.X) + " " + quote(e.Y) + ")"
	}
	op := map[string]string{"==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge"}[e.Op]
	return "(.cmp ." + op + " " + quote(e.X) + " " + quote(e.Y) + ")"
}
