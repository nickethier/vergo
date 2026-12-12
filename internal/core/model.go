package core

import (
	"fmt"
	"slices"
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
	v.quote = true
	if loop {
		quoted = v.node(v.p.Step)
	}
	pre := v.node(v.p.Entry)
	if v.mid != nil {
		_, n, _ := wordSum(v.mid)
		fmt.Fprintf(&b, "def midpoint (lo hi : Nat) := ((lo + hi) %% (2 * indexLimit)) / %d\n", uint64(1)<<n)
	}
	if v.mode == "scalar" {
		b.WriteString("inductive Outcome where\n  | flag (b : Bool)\n  | number (n : Nat)\n  | divideByZero\n  deriving DecidableEq, Repr\n")
	}
	if v.stepType == "Step" {
		done := " (r : Nat)"
		if v.mode == "scan" || v.mode == "signed" {
			done = " (r : Int)"
		}
		if v.mode == "binary" {
			done += " (found : Bool)"
		}
		b.WriteString("inductive Step where\n  | next" + v.slotBind + "\n  | done" + done + "\n  | invalid | panic | exhausted\n  deriving DecidableEq, Repr\n")
	}
	args := strings.Join(v.names, " ")
	if !loop {
		if v.mode == "scan" {
			b.WriteString(define("entry", v.bind, v.out, entry))
			entry = app("entry", v.names)
		}
		b.WriteString(define("implementation", v.bind, v.out, entry))
		b.WriteString("\n-- Agreement certificate\n")
		b.WriteString(define("program", v.bind, "Vergo.Code "+par(v.out), pre))
		b.WriteString(define("interpreted", v.bind, v.out, "Vergo.eval "+par(app("program", v.names))))
		b.WriteString("def Agreement : Prop := " + forall(v.bind, app("implementation", v.names)+" = "+app("interpreted", v.names)) + "\n")
		proof := "intros; rfl"
		if v.mode == "scan" {
			proof = "intro xs ys key; unfold implementation entry interpreted program; cases " + v.binding + " <;> rfl"
		}
		b.WriteString("theorem validated : Agreement := by unfold Agreement; " + proof + "\n")
		return b.String()
	}
	n := len(v.slots)
	ts := make([]string, n)
	for i := range ts {
		ts[i] = "Nat"
		if v.mode == "signed" {
			ts[i] = "Int"
		}
	}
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
	edgeFinish := "| other => .inr other"
	if v.out != "Step" {
		d := "r"
		out := "r"
		if v.mode == "binary" {
			d = "r found"
			out = "(r, found)"
		}
		finish = "| .done " + d + " => some " + out + "\n    | _ => none"
		edgeFinish = "| .done " + d + " => .inr (some " + out + ")\n  | _ => .inr none"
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
	if slices.Contains(v.callee, "Mid") {
		stepProof = "unfold step code; cases " + v.binding + " <;> rfl"
	}
	stepEq := stepCall + " " + slots + " = Vergo.eval (" + app("code", v.names) + " " + slots + ")"
	initEq := app("entry", v.names) + " = Vergo.eval (" + app("start", v.names) + ")"
	runEq := run + " fuel " + slots + " = " + app("drive", v.names) + " fuel " + tuple(v.slots)
	implEq := app("implementation", v.names) + " = " + app("interpreted", v.names)
	fmt.Fprintf(&b, `
theorem step_valid%s%s : %s := by %s
theorem entry_valid%s : %s := by rfl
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
`, v.bind, v.slotBind, stepEq, stepProof, v.bind, initEq, v.bind, v.slotBind, runEq, slots, args, slots, forall(v.bind+v.slotBind, stepEq), forall(v.bind, initEq), forall(v.bind+" (fuel : Nat)"+v.slotBind, runEq), forall(v.bind, implEq), args, args)
	return b.String()
}
