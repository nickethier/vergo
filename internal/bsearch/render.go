package bsearch

import (
	_ "embed"
	"fmt"
)

//go:embed search.lean
var interpreter string

// Render emits an executable two-index model and a separate interpretation
// of the extracted search parameters. Both invoke the supplied cmp model.
// uint(int(lo+hi)) preserves the low Bits bits, even on signed overflow.
// Shift is positive, so converting the shifted result back to int is exact.
func Render(p *Program) (model, cert string, err error) {
	if err = validate(p); err != nil {
		return "", "", err
	}
	op := map[string]string{"<": "<", "<=": "≤", ">": ">", ">=": "≥", "==": "=", "!=": "≠"}
	args := "((xs[midpoint lo hi]?).getD 0) key"
	if p.ReverseArgs {
		args = "key ((xs[midpoint lo hi]?).getD 0)"
	}
	finish := fmt.Sprintf(".done lo (decide (((xs[lo]?).getD 0) %s key) || (isNaN ((xs[lo]?).getD 0) && isNaN key))", op[p.Equality])
	// Only the strict length test witnesses that the final read is safe.
	if p.ExitTest != "<" {
		finish = "if lo < xs.length then " + finish + " else .invalid"
	}
	model = fmt.Sprintf(source, uint64(1)<<(p.Bits-1), uint64(1)<<p.Shift, op[p.NaNTest], op[p.LoopTest], args, p.Advance, op[p.ExitTest], finish)
	tag := map[string]string{"<": "lt", "<=": "le", ">": "gt", ">=": "ge", "==": "eq", "!=": "ne"}
	cert = fmt.Sprintf(interpreter, p.Bits, p.Shift, p.Advance, p.ReverseArgs, tag[p.LoopTest], tag[p.ExitTest], tag[p.Equality], tag[p.NaNTest])
	return model, cert, nil
}

const source = `import Std

def indexLimit : Nat := %d

def midpoint (lo hi : Nat) := ((lo + hi) %% (2 * indexLimit)) / %d

def isNaN (x : Nat) : Bool := decide (x %s x)

inductive Step where
  | next (l h : Nat)
  | done (r : Nat) (found : Bool)
  | invalid
  deriving DecidableEq, Repr

def step (xs : List Nat) (key lo hi : Nat) : Step :=
  if lo %s hi then
    if midpoint lo hi < xs.length then
      if Cmp.implementation %s then
        if midpoint lo hi + %[6]d < indexLimit then .next (midpoint lo hi + %[6]d) hi else .invalid
      else .next lo (midpoint lo hi)
    else .invalid
  else if lo %s xs.length then
    %s
  else .done lo false

def run (xs : List Nat) (key : Nat) : Nat → Nat → Nat → Option (Nat × Bool)
  | 0, _, _ => none
  | fuel+1, lo, hi =>
    match step xs key lo hi with
    | .done i b => some (i, b)
    | .next l h => run xs key fuel l h
    | .invalid => none

def implementation (xs : List Nat) (key : Nat) :=
  run xs key (xs.length+1) 0 xs.length
`
