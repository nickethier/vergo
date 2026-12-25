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

// Preserve names in existing proof modules when extending result arity.
func (v *view) resultNames() []string {
	if len(v.resultTypes) <= 2 {
		return []string{"r", "found"}[:len(v.resultTypes)]
	}
	return numbered("r", len(v.resultTypes))
}

func (v *view) stepDeclaration() string {
	if v.p.Step == nil && v.encoding != stepResult {
		return ""
	}
	names := v.resultNames()
	done := ""
	for i, t := range v.resultTypes {
		done += binder(names[i:i+1], t)
	}
	fault := "panic"
	if v.p.Writable && v.p.genericLoop() {
		fault += binder([]string{"xs"}, v.leanType("[]uint64"))
	}
	if v.p.hasMemory() && v.p.genericLoop() {
		w := v.p.MemoryWidth()
		names := numbered("obj", w)
		if w == 2 {
			names = []string{"a", "b"}
		}
		fault += binder(names, v.leanType(v.p.Inputs[w]))
	}
	deriving := "  deriving DecidableEq, Repr\n"
	if v.derivesLater {
		deriving = ""
	}
	return "inductive Step where\n  | next" + v.slotBind + "\n  | done" + done + "\n  | invalid | " + fault + " | exhausted\n" + deriving
}

func (v *view) render(stepDeclared bool) string {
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
	if !stepDeclared {
		b.WriteString(v.stepDeclaration())
	}
	b.WriteString(v.renderRuns())
	b.WriteString(v.renderBlocks(false))
	args := strings.Join(v.names, " ")
	if !loop && v.p.OwnFuel {
		return b.String() + v.renderFueled(entry, pre)
	}
	if !loop {
		if v.encoding == stepResult {
			b.WriteString(define("entry", v.bind, v.out, entry))
			entry = app("entry", v.names)
		}
		b.WriteString(define("implementation", v.bind, v.out, entry))
		b.WriteString("\n-- Agreement certificate\n")
		b.WriteString(v.renderBlocks(true))
		b.WriteString(define("program", v.bind, "Vergo.Code "+par(v.out), pre))
		b.WriteString(define("interpreted", v.bind, v.out, "Vergo.eval "+par(app("program", v.names))))
		b.WriteString("def Agreement : Prop := " + forall(v.bind, app("implementation", v.names)+" = "+app("interpreted", v.names)) + "\n")
		steps := []string{"Vergo.eval", "Vergo.value"}
		if v.p.stepwise() {
			steps = stepwiseLemmas
		}
		proof := "intros; rfl"
		if v.bind == "" {
			proof = "rfl"
		}
		if v.acyclicCalls != nil || v.orderedCalls != nil {
			lemmas := []string{"implementation", "interpreted", "program", "Vergo.eval_bindOption"}
			lemmas = append(append(lemmas, steps...), "Vergo.read")
			if v.p.Writable || indexedSliceRead(v.p) {
				// Quotation uses Int.ofNat where the executable uses a coercion.
				lemmas = append(lemmas, "Int.ofNat_eq_natCast")
			}
			for _, c := range v.calls {
				lemmas = append(lemmas, "← "+c.ns+".implementation_eq_interpreted")
			}
			proof = "intros; simp only [" + strings.Join(lemmas, ", ") + "]"
			// A composed call or computed store can leave definitionally equal
			// wrapping primitives under a binder after simplification.
			if (!v.checkedIndices && len(v.acyclicCalls) != 0) || visitExpressions(v.p, func(e *Expr) bool {
				if e.Op == "read" && e.Args[1].Op == "convert" {
					_, _, sum := wordSum(e.Args[1])
					return !sum
				}
				return e.Op == "store" && e.Args[2].Op != "const" && e.Args[2].Op != "read"
			}) {
				proof += " <;> rfl"
			}
		}
		if v.encoding == stepResult {
			proof = "intro " + args + "; unfold implementation entry interpreted program; rw [← " + v.bindingProof + "]; cases " + v.binding + " <;> rfl"
		}
		if v.encoding == directResult && v.acyclicCalls == nil && v.orderedCalls == nil && v.p.stepwise() {
			lemmas := append([]string{"implementation", "interpreted", "program"}, steps...)
			for _, c := range v.calls {
				lemmas = append(lemmas, c.ns+".implementation_eq_interpreted")
			}
			proof = "intros; simp only [" + strings.Join(lemmas, ", ") + "] <;> rfl"
			b.WriteString("set_option linter.unusedSimpArgs false in\n")
		}
		if v.acyclicCalls != nil || v.orderedCalls != nil {
			b.WriteString("set_option linter.unusedSimpArgs false in\n")
		}
		if v.encoding == panicResult {
			b.WriteString("set_option linter.unusedSimpArgs false in\n")
			lemmas := append([]string{"implementation", "interpreted", "program"}, steps...)
			if len(v.callBindings) > 0 {
				if v.p.FailureState {
					lemmas = append(lemmas, "Vergo.Outcome.eval_bindOr")
				} else {
					lemmas = append(lemmas, "Vergo.Outcome.bind", "Vergo.Outcome.eval_check")
				}
			}
			proof = "intros; "
			for i, call := range v.calls {
				h := fmt.Sprintf("h%d", i)
				proof += "have " + h + " := " + call.ns + ".validated; unfold " + call.ns + ".Agreement at " + h + "; "
				lemmas = append(lemmas, "← "+h)
			}
			proof += "simp only [" + strings.Join(lemmas, ", ") + "] <;> rfl"
		}
		if len(v.p.Blocks) > 0 {
			proof = "intros; " + blockProof(v.p.Entry, "implementation", "interpreted", "program")
		}
		b.WriteString("theorem validated : Agreement := by unfold Agreement; " + proof + "\n")
		fmt.Fprintf(&b, "theorem implementation_eq_interpreted%s : %s = %s := %s\n", v.bind, app("implementation", v.names), app("interpreted", v.names), app("validated", v.names))
		return b.String()
	}
	return b.String() + v.renderLoop(step, entry, quoted, pre, v.resultNames())
}

func (v *view) renderRunRec() string {
	args := strings.Join(v.names, " ")
	return fmt.Sprintf(`
def runRec : Nat → %s → %s
  | 0%s => none
  | d+1, %s => invoke (runRec d) %s
`, strings.Join(v.types(v.p.Inputs), " → "), v.out, strings.Repeat(", _", len(v.names)), strings.Join(v.names, ", "), args) +
		define("implementation", v.bind, v.out, "runRec ("+v.names[0]+".length + 1) "+args)
}

func (v *view) renderRecursionAgreement() string {
	args := strings.Join(v.names, " ")
	types := strings.Join(v.types(v.p.Inputs), " → ")
	zero := strings.TrimSpace(strings.Repeat("_ ", len(v.names)))
	return define("interpretRec", "", "Nat → "+types+" → "+v.out, "Vergo.driveRec (fun "+zero+" => none) interpretInvocation") +
		define("interpreted", v.bind, v.out, "interpretRec ("+v.names[0]+".length + 1) "+args) + fmt.Sprintf(`
theorem recursion_valid (depth : Nat)%[1]s :
    runRec depth %[2]s = interpretRec depth %[2]s := by
  induction depth generalizing %[2]s with
  | zero => rfl
  | succ d ih =>
    have h : runRec d = interpretRec d := by
      funext %[2]s
      apply ih
    rw [runRec, h, invocation_valid]
    rfl

theorem implementation_eq_interpreted%[1]s :
    implementation %[2]s = interpreted %[2]s := recursion_valid _ %[2]s
`, v.bind, args)
}

func (v *view) renderLoop(step, entry, quoted, pre string, resultNames []string) string {
	var b strings.Builder
	bind, names := v.bind, v.names
	if v.p.Recursive {
		bind = binder([]string{"recur"}, strings.Join(v.types(v.p.Inputs), " → ")+" → "+v.out) + bind
		names = append([]string{"recur"}, names...)
	}
	if v.p.OwnFuel {
		bind += " (budget : Nat)"
		names = append(slices.Clone(names), "budget")
	}
	args := strings.Join(names, " ")
	n := len(v.slots)
	ts := v.slotTypes
	state := par(strings.Join(ts, " × "))
	vars := numbered("a", n)
	vs := strings.Join(vars, " ")
	unpack := v.loopState()
	if n > 1 {
		unpack = "let " + tuple(vars) + " := " + v.loopState() + "; " + app("code", names) + " " + vs
	} else {
		unpack = app("code", names) + " " + v.loopState()
	}
	stepCall := app("step", names)
	run := app("run", names)
	bodyName, evalName := "implementation", "interpreted"
	if v.p.Recursive {
		bodyName, evalName = "invoke", "interpretInvocation"
	}
	finish := "| other => other"
	edgeFinish := v.quoteFinish()
	if v.out != "Step" {
		d := strings.Join(resultNames, " ")
		out := tuple(resultNames)
		finish = "| .done " + d + " => some " + out + "\n    | _ => none"
	}
	b.WriteString(define("step", bind+v.slotBind, "Step", step))
	b.WriteString(define("entry", bind, "Step", entry))
	fmt.Fprintf(&b, "\ndef run%s : Nat → %s → %s\n  | 0%s => %s\n  | f+1, %s =>\n    match %s %s with\n    | .next %s => %s f %s\n    %s\n", bind, strings.Join(ts, " → "), v.out, strings.Repeat(", _", n), v.timeout, strings.Join(v.slots, ", "), stepCall, strings.Join(v.slots, " "), vs, run, vs, finish)
	// The call starts with all of its fuel.
	boundary, outer := bind, names
	if v.p.OwnFuel {
		boundary, outer = v.bind, append(slices.Clone(v.names), "fuel")
	}
	if v.p.genericLoop() {
		boundary += " (fuel : Nat)"
	}
	impl := "match " + app("entry", outer) + " with\n  | .next " + vs + " => " + app("run", outer) + " " + v.budget + " " + vs + "\n  " + strings.ReplaceAll(finish, "\n    ", "\n  ")
	b.WriteString(define(bodyName, boundary, v.out, impl))
	if v.p.Recursive {
		b.WriteString(v.renderRunRec())
	}
	b.WriteString("\n-- Agreement certificate\n")
	b.WriteString(v.renderBlocks(true))
	b.WriteString(define("code", bind+v.slotBind, "Vergo.Code Step", quoted))
	b.WriteString(define("start", bind, "Vergo.Code Step", pre))
	b.WriteString("def edge : Step → Sum " + state + " " + par(v.out) + "\n  | .next " + vs + " => .inl " + tuple(vars) + "\n  " + edgeFinish + "\n")
	driver := "Vergo.drive (fun " + v.loopState() + " : " + state + " => " + unpack + ") edge " + v.timeout
	b.WriteString(define("drive", bind, "Nat → "+state+" → "+v.out, driver))
	b.WriteString(define(evalName, boundary, v.out, "match edge (Vergo.eval ("+app("start", outer)+")) with\n  | .inl "+v.loopState()+" => "+app("drive", outer)+" "+v.budget+" "+v.loopState()+"\n  | .inr r => r"))
	slots := strings.Join(v.slots, " ")
	stepProof := "rfl"
	if v.binding != "" {
		stepProof = "unfold step code; rw [← " + v.bindingProof + "]; cases " + v.binding + " <;> rfl"
	}
	entryProof := "rfl"
	// Total loop helpers need no effect binding, but their independent
	// definitions still compose via the callee agreement theorem.
	if len(v.orderedCalls) != 0 || v.p.genericLoop() && len(v.calls) != 0 {
		lemmas := []string{"Vergo.eval_bindOption", "Vergo.eval", "Vergo.value"}
		for _, c := range v.calls {
			lemmas = append(lemmas, "← "+c.ns+".implementation_eq_interpreted")
		}
		if v.p.OwnFuel {
			lemmas = append(lemmas, "Vergo.Run.eval_check")
		}
		if v.p.catchesPanics() {
			lemmas = append(lemmas, "Vergo.Outcome.eval_bindOr")
		}
		simp := strings.Join(lemmas, ", ")
		stepProof = "simp only [step, code, " + simp + "] <;> rfl"
		entryProof = "simp only [entry, start, " + simp + "] <;> rfl"
	}
	if len(v.p.Blocks) > 0 {
		stepProof = blockProof(v.p.Step, "step", "code")
		entryProof = blockProof(v.p.Entry, "entry", "start")
	}
	stepEq := stepCall + " " + slots + " = Vergo.eval (" + app("code", names) + " " + slots + ")"
	initEq := app("entry", names) + " = Vergo.eval (" + app("start", names) + ")"
	runEq := run + " fuel " + slots + " = " + app("drive", names) + " fuel " + tuple(v.slots)
	parameters := outer
	if v.p.genericLoop() && !v.p.OwnFuel {
		parameters = append(append([]string{}, names...), "fuel")
	}
	implEq := app(bodyName, parameters) + " = " + app(evalName, parameters)
	invokeThm := "implementation_eq_interpreted"
	if v.p.Recursive {
		invokeThm = "invocation_valid"
	}
	entered := strings.Join(outer, " ")
	joined := fmt.Sprintf("rw [%s, %s, entry_valid]\n  cases Vergo.eval (start %s) <;> simp [edge, run_valid]", bodyName, evalName, entered)
	if v.unfoldsCalls() {
		// rw would also try to close the goal by evaluating the call.
		joined = fmt.Sprintf("unfold %s %s\n  simp only [entry_valid]\n  generalize Vergo.eval (start %s) = e\n  cases e <;> simp only [edge, run_valid]", bodyName, evalName, entered)
	}
	fmt.Fprintf(&b, `
set_option linter.unusedSimpArgs false in
theorem step_valid%s%s : %s := by %s
set_option linter.unusedSimpArgs false in
theorem entry_valid%s : %s := by %s
theorem run_valid%s (fuel : Nat)%s : %s := by
  induction fuel generalizing %s with
  | zero => rfl
  | succ f ih =>
    rw [run, drive, Vergo.drive, step_valid]
    cases Vergo.eval (code %s %s) <;> simp [edge, ih, drive]

theorem %s%s : %s := by
  %s
`, bind, v.slotBind, stepEq, stepProof, bind, initEq, entryProof, bind, v.slotBind, runEq, slots, args, slots, invokeThm, boundary, implEq, joined)
	claims := []string{forall(bind+v.slotBind, stepEq), forall(bind, initEq), forall(bind+" (fuel : Nat)"+v.slotBind, runEq), forall(boundary, implEq)}
	proofs := []string{"step_valid", "entry_valid", "run_valid", invokeThm}
	if v.p.Recursive {
		b.WriteString(v.renderRecursionAgreement())
		claims = append(claims, forall(" (depth : Nat)"+v.bind, app("runRec depth", v.names)+" = "+app("interpretRec depth", v.names)), forall(v.bind, app("implementation", v.names)+" = "+app("interpreted", v.names)))
		proofs = append(proofs, "recursion_valid", "implementation_eq_interpreted")
	}
	fmt.Fprintf(&b, "\ndef Agreement : Prop :=\n  (%s)\ntheorem validated : Agreement := ⟨%s⟩\n", strings.Join(claims, ") ∧ ("), strings.Join(proofs, ", "))
	if v.p.genericLoop() && !v.p.OwnFuel {
		b.WriteString(v.renderFuelLaw())
	}
	// Only a unary region transformer can be lifted to an arbitrary window.
	if !v.p.genericLoop() && v.p.Writable && len(v.p.Inputs) == 1 && len(v.p.Results) == 1 {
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
