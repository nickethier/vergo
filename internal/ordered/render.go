package ordered

import (
	_ "embed"
	"fmt"
	"strings"
)

//go:embed interpreter.lean
var semantics string

// Render expressions separately from the constructor tags consumed by Lean.
func Render(p *Program) (model, cert string, err error) {
	if err = validate(p); err != nil {
		return "", "", err
	}
	limit := uint64(1) << (p.Bits - 1)
	op := map[string]string{"<": "<", ">": ">", "==": "=", "!=": "≠", "<=": "≤", ">=": "≥"}
	tag := map[string]string{"<": "lt", ">": "gt", "==": "eq", "!=": "ne", "<=": "le", ">=": "ge"}
	const x = "(xs[i.toNat]?.getD 0)"
	y := "(ys[i.toNat]?.getD 0)"
	if p.Result == "bool" {
		y = "(xs[(i-1).toNat]?.getD 0)"
	}
	args := x + " " + y
	if p.ReverseArgs {
		args = y + " " + x
	}
	var body, initial, quoted string
	if p.Result == "bool" {
		initial = "((xs.length : Int) - 1)"
		body = fmt.Sprintf(`if i %s 0 then
    (if 0 ≤ i ∧ i < (xs.length : Int) then
      (if 0 ≤ i-1 ∧ i-1 < (xs.length : Int) then
        (if Cmp.implementation %s then .done (%d) else .next (i-1))
      else .invalid)
    else .invalid)
  else .done (%d)`, op[p.LoopTest], args, p.Early, p.Final)
		quoted = fmt.Sprintf("(.descending .%s %t (%d) (%d))", tag[p.LoopTest], p.ReverseArgs, p.Early, p.Final)
	} else {
		initial = "0"
		body = fmt.Sprintf(`if i %s (xs.length : Int) then
    (if 0 ≤ i ∧ i < (xs.length : Int) then
      (if i %s (ys.length : Int) then .done (%d) else
        (if 0 ≤ i ∧ i < (ys.length : Int) then
          (if Cmp.implementation %s %s 0 then .done (Cmp.implementation %s)
            else (if i+1 < indexLimit then .next (i+1) else .invalid))
        else .invalid))
    else .invalid)
  else (if (xs.length : Int) %s (ys.length : Int) then .done (%d) else .done (%d))`,
			op[p.LoopTest], op[p.EndTest], p.Early, args, op[p.ReturnTest], args, op[p.LengthTest], p.Short, p.Final)
		quoted = fmt.Sprintf("(.ascending .%s .%s .%s .%s %t (%d) (%d) (%d))", tag[p.LoopTest], tag[p.EndTest], tag[p.ReturnTest], tag[p.LengthTest], p.ReverseArgs, p.Early, p.Short, p.Final)
	}
	model = fmt.Sprintf(`import Std

def indexLimit : Int := %d
inductive Step where
  | next (j : Int)
  | done (v : Int)
  | invalid | exhausted
  deriving DecidableEq, Repr

set_option linter.unusedVariables false in
def step (xs ys : List Nat) (i : Int) : Step :=
  %s

def run (xs ys : List Nat) : Nat → Int → Step
  | 0, _ => .exhausted
  | f+1, i =>
    match step xs ys i with
    | .next j => run xs ys f j
    | other => other

def implementation (xs ys : List Nat) := run xs ys (xs.length+1) %s
`, limit, body, initial)
	// Only one comparator type is in scope. Instantiate the interpreter at that
	// type instead of introducing an unused external comparator assumption.
	less, compare := "fun _ _ => false", "fun _ _ => 0"
	if p.Result == "bool" {
		less = "Cmp.implementation"
	} else {
		compare = "Cmp.implementation"
	}
	cert = strings.NewReplacer("@LESS@", less, "@COMPARE@", compare, "@WIDTH@", fmt.Sprint(p.Bits-1), "@BODY@", quoted).Replace(semantics)
	return model, cert, nil
}
