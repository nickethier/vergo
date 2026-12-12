package core

import (
	"fmt"
	"strings"
)

func tuple(xs []string) string {
	if len(xs) == 1 {
		return xs[0]
	}
	return par(strings.Join(xs, ", "))
}
func app(name string, args []string) string {
	if len(args) == 0 {
		return name
	}
	return name + " " + strings.Join(args, " ")
}
func define(name, bind, t, body string) string {
	return "\nset_option linter.unusedVariables false in\ndef " + name + bind + " : " + t + " :=\n  " + body + "\n"
}
func forall(bind, goal string) string {
	if bind == "" {
		return goal
	}
	return "∀" + bind + ", " + goal
}
func (v *view) render() string {
	var b strings.Builder
	loop := v.p.Step != nil
	step, quoted := "", ""
	if loop {
		step = v.node(v.p.Step)
	}
	entry := v.node(v.p.Entry)
	if loop {
		quoted = v.quoteNode(v.p.Step)
	}
	pre := v.quoteNode(v.p.Entry)
	if v.mid != nil {
		_, n, _ := wordSum(v.mid)
		fmt.Fprintf(&b, "def midpoint (lo hi : Nat) := ((lo + hi) %% (2 * indexLimit)) / %d\n", uint64(1)<<n)
	}
	if v.encoding == scalarResult {
		b.WriteString("inductive Outcome where\n  | flag (b : Bool)\n  | number (n : Nat)\n  | divideByZero\n  deriving DecidableEq, Repr\n")
	}
	// Preserve names in existing proof modules when extending result arity.
	resultNames := numbered("r", len(v.resultTypes))
	if len(resultNames) <= 2 {
		resultNames = []string{"r", "found"}[:len(resultNames)]
	}
	if loop || v.encoding == stepResult {
		done := ""
		for i, t := range v.resultTypes {
			done += binder(resultNames[i:i+1], t)
		}
		b.WriteString("inductive Step where\n  | next" + v.slotBind + "\n  | done" + done + "\n  | invalid | panic | exhausted\n  deriving DecidableEq, Repr\n")
	}
	args := strings.Join(v.names, " ")
	if !loop {
		if v.encoding == stepResult {
			b.WriteString(define("entry", v.bind, v.out, entry))
			entry = app("entry", v.names)
		}
		b.WriteString(define("implementation", v.bind, v.out, entry))
		b.WriteString("\n-- Agreement certificate\n")
		b.WriteString(define("program", v.bind, "Vergo.Code "+par(v.out), pre))
		b.WriteString(define("interpreted", v.bind, v.out, "Vergo.eval "+par(app("program", v.names))))
		b.WriteString("def Agreement : Prop := " + forall(v.bind, app("implementation", v.names)+" = "+app("interpreted", v.names)) + "\n")
		proof := "intros; rfl"
		if v.bind == "" {
			proof = "rfl"
		}
		if v.acyclicCalls != nil {
			lemmas := []string{"implementation", "interpreted", "program", "Vergo.eval_bindOption", "Vergo.eval", "Vergo.value", "Vergo.read"}
			for _, c := range v.calls {
				lemmas = append(lemmas, "← "+c.ns+".implementation_eq_interpreted")
			}
			proof = "intros; simp only [" + strings.Join(lemmas, ", ") + "]"
		}
		if v.encoding == stepResult {
			proof = "intro " + args + "; unfold implementation entry interpreted program; rw [← " + v.bindingProof + "]; cases " + v.binding + " <;> rfl"
		}
		if v.acyclicCalls != nil {
			b.WriteString("set_option linter.unusedSimpArgs false in\n")
		}
		b.WriteString("theorem validated : Agreement := by unfold Agreement; " + proof + "\n")
		fmt.Fprintf(&b, "theorem implementation_eq_interpreted%s : %s = %s := %s\n", v.bind, app("implementation", v.names), app("interpreted", v.names), app("validated", v.names))
		return b.String()
	}
	n := len(v.slots)
	ts := v.slotTypes
	state := par(strings.Join(ts, " × "))
	vars := numbered("a", n)
	vs := strings.Join(vars, " ")
	unpack := "s"
	if n > 1 {
		unpack = "let " + tuple(vars) + " := s; " + app("code", v.names) + " " + vs
	} else {
		unpack = app("code", v.names) + " s"
	}
	stepCall := app("step", v.names)
	run := app("run", v.names)
	finish := "| other => other"
	edgeFinish := v.quoteFinish()
	if v.out != "Step" {
		d := strings.Join(resultNames, " ")
		out := tuple(resultNames)
		finish = "| .done " + d + " => some " + out + "\n    | _ => none"
	}
	b.WriteString(define("step", v.bind+v.slotBind, "Step", step))
	b.WriteString(define("entry", v.bind, "Step", entry))
	fmt.Fprintf(&b, "\ndef run%s : Nat → %s → %s\n  | 0%s => %s\n  | f+1, %s =>\n    match %s %s with\n    | .next %s => %s f %s\n    %s\n", v.bind, strings.Join(ts, " → "), v.out, strings.Repeat(", _", n), v.timeout, strings.Join(v.slots, ", "), stepCall, strings.Join(v.slots, " "), vs, run, vs, finish)
	impl := "match " + app("entry", v.names) + " with\n  | .next " + vs + " => " + run + " " + v.budget + " " + vs + "\n  " + strings.ReplaceAll(finish, "\n    ", "\n  ")
	b.WriteString(define("implementation", v.bind, v.out, impl))
	b.WriteString("\n-- Agreement certificate\n")
	b.WriteString(define("code", v.bind+v.slotBind, "Vergo.Code Step", quoted))
	b.WriteString(define("start", v.bind, "Vergo.Code Step", pre))
	b.WriteString("def edge : Step → Sum " + state + " " + par(v.out) + "\n  | .next " + vs + " => .inl " + tuple(vars) + "\n  " + edgeFinish + "\n")
	driver := "Vergo.drive (fun s : " + state + " => " + unpack + ") edge " + v.timeout
	b.WriteString(define("drive", v.bind, "Nat → "+state+" → "+v.out, driver))
	b.WriteString(define("interpreted", v.bind, v.out, "match edge (Vergo.eval ("+app("start", v.names)+")) with\n  | .inl s => "+app("drive", v.names)+" "+v.budget+" s\n  | .inr r => r"))
	slots := strings.Join(v.slots, " ")
	stepProof := "rfl"
	if v.binding != "" {
		stepProof = "unfold step code; rw [← " + v.bindingProof + "]; cases " + v.binding + " <;> rfl"
	}
	entryProof := "rfl"
	if hasWritableCallees(v.p) {
		var agreements []string
		for i, q := range v.p.Callees {
			if q.Writable {
				agreements = append(agreements, "← "+v.calls[i].ns+".validated.2.2.2")
			}
		}
		simp := "Vergo.eval_bindOption, Vergo.eval, Vergo.value, " + strings.Join(agreements, ", ")
		stepProof = "first | rfl | simp only [step, code, " + simp + "] <;> rfl"
		entryProof = "first | rfl | simp only [entry, start, " + simp + "] <;> rfl"
	}
	stepEq := stepCall + " " + slots + " = Vergo.eval (" + app("code", v.names) + " " + slots + ")"
	initEq := app("entry", v.names) + " = Vergo.eval (" + app("start", v.names) + ")"
	runEq := run + " fuel " + slots + " = " + app("drive", v.names) + " fuel " + tuple(v.slots)
	implEq := app("implementation", v.names) + " = " + app("interpreted", v.names)
	fmt.Fprintf(&b, `
theorem step_valid%s%s : %s := by %s
theorem entry_valid%s : %s := by %s
theorem run_valid%s (fuel : Nat)%s : %s := by
  induction fuel generalizing %s with
  | zero => rfl
  | succ f ih =>
    rw [run, drive, Vergo.drive, step_valid]
    cases Vergo.eval (code %s %s) <;> simp [edge, ih, drive]

def Agreement : Prop :=
  (%s) ∧ (%s) ∧ (%s) ∧ (%s)
theorem validated : Agreement := by
  refine ⟨step_valid, entry_valid, run_valid, ?_⟩
  intro %s
  rw [implementation, interpreted, entry_valid]
  cases Vergo.eval (start %s) <;> simp [edge, run_valid]
`, v.bind, v.slotBind, stepEq, stepProof, v.bind, initEq, entryProof, v.bind, v.slotBind, runEq, slots, args, slots, forall(v.bind+v.slotBind, stepEq), forall(v.bind, initEq), forall(v.bind+" (fuel : Nat)"+v.slotBind, runEq), forall(v.bind, implEq), args, args)
	// Only a unary region transformer can be lifted to an arbitrary window.
	if v.p.Writable && len(v.p.Inputs) == 1 && len(v.p.Results) == 1 {
		b.WriteString(`
-- The caller lends a single writable window into a backing array.
def onView (before xs after : List Nat) : Option (List Nat) :=
  (implementation xs).map (fun ys => before ++ ys ++ after)

def onRange (backing : List Nat) (lo hi : Nat) : Option (List Nat) :=
  if lo ≤ hi ∧ hi ≤ backing.length then
    onView (backing.take lo) ((backing.drop lo).take (hi - lo)) (backing.drop hi)
  else none

theorem onView_valid (before xs after : List Nat) :
    onView before xs after =
      (interpreted xs).map (fun ys => before ++ ys ++ after) := by
  unfold onView
  rw [validated.2.2.2 xs]
`)
	}
	return b.String()
}
