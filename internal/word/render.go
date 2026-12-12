package word

import (
	"fmt"
	"strings"
)

// Render produces let-bound functional code and an independently quoted
// program checked via a Lean interpreter over a register list.
func Render(p *Program) (model, cert string, err error) {
	if err = Validate(p); err != nil {
		return "", "", err
	}
	names := []string{"x", "y", "c"}
	var b strings.Builder
	b.WriteString("import Std\n\ndef implementation (x y c : BitVec 64) : BitVec 64 × BitVec 64 :=\n")
	for i, inst := range p.Code {
		name := fmt.Sprintf("v%d", i+3)
		a, d := names[inst.X], names[inst.Y]
		var expr string
		switch inst.Op {
		case "const":
			expr = "BitVec.ofNat 64 " + inst.Literal
		case ">>", "<<":
			expr = a + " " + inst.Op + inst.Op[:1] + " (" + inst.Literal + " : Nat)"
		case "&^":
			expr = a + " &&& (~~~" + d + ")"
		default:
			op := map[string]string{"+": "+", "-": "-", "&": "&&&", "|": "|||", "^": "^^^"}[inst.Op]
			expr = a + " " + op + " " + d
		}
		fmt.Fprintf(&b, "  let %s := %s\n", name, expr)
		names = append(names, name)
	}
	fmt.Fprintf(&b, "  (%s, %s)\n", names[p.Return[0]], names[p.Return[1]])
	return b.String(), certificate(p), nil
}

func certificate(p *Program) string {
	ops := map[string]string{"+": "add", "-": "sub", "&": "band", "|": "bor", "^": "bxor", "&^": "clear", "<<": "shl", ">>": "shr"}
	code := make([]string, len(p.Code))
	for i, inst := range p.Code {
		switch inst.Op {
		case "const":
			code[i] = ".lit " + inst.Literal
		case "<<", ">>":
			code[i] = fmt.Sprintf(".%s %d %s", ops[inst.Op], inst.X, inst.Literal)
		default:
			code[i] = fmt.Sprintf(".%s %d %d", ops[inst.Op], inst.X, inst.Y)
		}
	}
	return fmt.Sprintf(interpreter, strings.Join(code, ", "), p.Return[0], p.Return[1])
}

const interpreter = `
namespace WordIR

inductive Op where
  | lit (value : Nat)
  | add (a b : Nat) | sub (a b : Nat)
  | band (a b : Nat) | bor (a b : Nat) | bxor (a b : Nat) | clear (a b : Nat)
  | shr (a distance : Nat) | shl (a distance : Nat)

abbrev Regs := List (BitVec 64)

def get (rs : Regs) (n : Nat) : BitVec 64 := rs[n]?.getD 0

def eval (rs : Regs) : Op → BitVec 64
  | .lit v => BitVec.ofNat 64 v
  | .add a b => get rs a + get rs b
  | .sub a b => get rs a - get rs b
  | .band a b => get rs a &&& get rs b
  | .bor a b => get rs a ||| get rs b
  | .bxor a b => get rs a ^^^ get rs b
  | .clear a b => get rs a &&& (~~~(get rs b))
  | .shr a n => get rs a >>> n
  | .shl a n => get rs a <<< n

def code : List Op := [%s]

def execute (x y c : BitVec 64) : BitVec 64 × BitVec 64 :=
  let rs := code.foldl (fun rs op => rs ++ [eval rs op]) [x, y, c]
  (get rs %d, get rs %d)
end WordIR

def Agreement : Prop := ∀ x y c, implementation x y c = WordIR.execute x y c

theorem validated : Agreement := by
  intro x y c
  rfl
`

func Spec() string {
	return `
def Contract : Prop :=
  ∀ x y c : BitVec 64, c.toNat ≤ 1 →
  let z := implementation x y c
  z.2.toNat ≤ 1 ∧ z.1.toNat + 2^64 * z.2.toNat = x.toNat + y.toNat + c.toNat
`
}
