package transition

import (
	"fmt"
	"strings"
	"text/template"
)

// Certificate emits a second representation of the validated byte program
// and a Lean proof that the generated step and bounded runner implement it.
// Append to Render(p) before checking the independent contract. This checks
// lowering from the quoted IR. Extraction and quotation remain trusted.
func Certificate(p *Program) (string, error) {
	if err := Validate(p); err != nil {
		return "", err
	}
	if p.Result != "uint8" {
		return "", fmt.Errorf("translation validation requires a byte loop")
	}
	inputs := make([]string, len(p.Inputs))
	slots := make([]string, len(p.Slots))
	init := make([]string, len(p.Slots))
	for i := range inputs {
		inputs[i] = fmt.Sprintf("x%d", i)
	}
	for i, s := range p.Slots {
		slots[i] = fmt.Sprintf("s%d", i)
		init[i] = quoteExpr(s.Init)
	}
	proof := "unfold step"
	if p.Step.Kind == "branch" {
		proof = "simp only [step, apply_ite Deep.observe]"
	}
	var buf strings.Builder
	err := certificateTemplate.Execute(&buf, map[string]string{
		"Input": strings.Join(inputs, " "),
		"Args":  strings.Join(inputs, ", "),
		"Slot":  strings.Join(slots, " "),
		"Slots": strings.Join(slots, ", "),
		"Init":  strings.Join(init, ", "),
		"Proof": proof,
		"Body":  quoteNode(p.Step),
	})
	return buf.String(), err
}

// Quote constructors independently of the model's infix operator renderer.
func quoteExpr(e *Expr) string {
	switch e.Kind {
	case "arg":
		return fmt.Sprintf("(.input %d)", e.Index)
	case "slot":
		return fmt.Sprintf("(.slot %d)", e.Index)
	case "const":
		return "(.lit " + e.Value + ")"
	}
	tag := map[string]string{"+": "add", "-": "sub"}[e.Kind]
	return "(." + tag + " " + quoteExpr(e.X) + " " + quoteExpr(e.Y) + ")"
}

func quoteNode(n *Node) string {
	switch n.Kind {
	case "return":
		return "(.done " + quoteExpr(n.Values[0]) + ")"
	case "next":
		vs := make([]string, len(n.Values))
		for i, v := range n.Values {
			vs[i] = quoteExpr(v)
		}
		return "(.next [" + strings.Join(vs, ", ") + "])"
	}
	c := n.Cond
	op := map[string]string{"==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge"}[c.Kind]
	return fmt.Sprintf("(.branch .%s %s %s %s %s)", op, quoteExpr(c.X), quoteExpr(c.Y), quoteNode(n.Yes), quoteNode(n.No))
}

// The interpreter uses lists rather than a variable-arity Step constructor.
// Validated argument and slot references have in-range indices. All next
// expressions read the same list, giving simultaneous assignment semantics.
var certificateTemplate = template.Must(template.New("certificate").Parse(`
namespace Deep
inductive E where
  | input (i : Nat)
  | slot (i : Nat)
  | lit (c : Nat)
  | add (a b : E)
  | sub (a b : E)

inductive Rel where
  | eq | ne | lt | le | gt | ge

inductive Node where
  | branch (op : Rel) (a b : E) (yes no : Node)
  | next (vs : List E)
  | done (result : E)

inductive Result where
  | next (vs : List Nat)
  | done (r : Nat)

def eval (xs ss : List Nat) : E → Nat
  | .input i => xs[i]?.getD 0
  | .slot i => ss[i]?.getD 0
  | .lit n => n
  | .add x y => (eval xs ss x + eval xs ss y) % 256
  | .sub x y => (eval xs ss x + 256 - eval xs ss y) % 256

def choose (x y : Nat) (yes no : Result) : Rel → Result
  | .eq => if x = y then yes else no
  | .ne => if x ≠ y then yes else no
  | .lt => if x < y then yes else no
  | .le => if x ≤ y then yes else no
  | .gt => if x > y then yes else no
  | .ge => if x ≥ y then yes else no

def exec (xs ss : List Nat) : Node → Result
  | .branch op x y a b => choose (eval xs ss x) (eval xs ss y) (exec xs ss a) (exec xs ss b) op
  | .next vs => .next (vs.map (eval xs ss))
  | .done e => .done (eval xs ss e)

def drive (body : Node) (xs : List Nat) : Nat → List Nat → Option Nat
  | 0, _ => none
  | f+1, ss =>
    match exec xs ss body with
    | .next vs => drive body xs f vs
    | .done r => some r

def body : Node := {{.Body}}
def init : List E := [{{.Init}}]
def observe : Step → Result
  | .done r => .done r
  | .next {{.Slot}} => .next [{{.Slots}}]
end Deep

theorem step_equiv ({{.Input}} {{.Slot}} : Nat) :
    Deep.observe (step {{.Input}} {{.Slot}}) = Deep.exec [{{.Args}}] [{{.Slots}}] Deep.body := by
  {{.Proof}}
  rfl

theorem run_equiv ({{.Input}} fuel {{.Slot}} : Nat) :
    run {{.Input}} fuel {{.Slot}} = Deep.drive Deep.body [{{.Args}}] fuel [{{.Slots}}] := by
  induction fuel generalizing {{.Slot}} with
  | zero => rfl
  | succ f ih =>
    rw [run, Deep.drive, ← step_equiv]
    cases step {{.Input}} {{.Slot}} with
    | done r => rfl
    | next {{.Slot}} => exact ih {{.Slot}}

def StepAgreement : Prop :=
  (∀ {{.Input}} {{.Slot}} : Nat,
    Deep.observe (step {{.Input}} {{.Slot}}) = Deep.exec [{{.Args}}] [{{.Slots}}] Deep.body) ∧
  ({{if .Input}}∀ {{.Input}} : Nat, {{end}}implementation {{.Input}} =
    Deep.drive Deep.body [{{.Args}}] 256 (Deep.init.map (Deep.eval [{{.Args}}] [])))

theorem step_validated : StepAgreement := by
  refine ⟨step_equiv, ?_⟩
  {{if .Input}}intro {{.Input}}
  {{end}}unfold implementation
  rw [run_equiv]
  rfl
`))
