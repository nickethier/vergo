package core

import (
	"fmt"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A function on values can call itself. Its model takes fuel, and every such
// call gets one less than its caller got, so the model always ends. More fuel
// never changes a result, as with loops. A proof shows that some amount is
// enough, which means that the recursion ends.

const (
	RecursionAssumptionKey = "recursion"
	RecursionAssumption    = "The call stack is large enough for functions that call themselves. Go stops a program whose stack gets too large."
)

// callsItself reports whether p is a function on values that calls itself. The
// older Recursive transformers of a slice take their depth from its length.
func (p *Program) callsItself() bool {
	return p.Recursive && p.Step == nil && !p.Writable && !p.WritableReceiver
}

// callsDirectly reports whether the body of f has a call to g.
func callsDirectly(f, g *ssa.Function) bool {
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			if c, ok := inst.(ssa.CallInstruction); ok && c.Common().StaticCallee() == g {
				return true
			}
		}
	}
	return false
}

// recursionProblem says why the function that l lowers cannot call itself, or
// returns "".
func (l *lowering) recursionProblem() string {
	switch {
	case l.p.Writable || l.p.WritableReceiver || l.borrow != nil || len(l.lentParameters()) != 0:
		return "recursive call in a function that changes what a pointer or slice leads to"
	case l.header != nil || l.loops != nil:
		return "recursive call in a function with a loop"
	case l.callback != nil || l.graph.functions[l.f] != nil:
		return "recursive call in a function that takes a function"
	case l.fold != nil:
		return "recursive call in a copy of the function for fixed arguments"
	}
	return ""
}

// renderSelfCalls renders a function that calls itself. The agreement theorem
// uses induction on the fuel.
func (v *view) renderSelfCalls(body, code string) string {
	types := strings.Join(v.types(v.p.Inputs), " → ")
	if types != "" {
		types += " → "
	}
	names := strings.Join(v.names, " ")
	inner := binder([]string{"recur"}, types+v.out) + v.bind + " (fuel : Nat)"
	all := strings.Join(strings.Fields("recur "+names+" fuel"), " ")
	bind := v.bind + " (fuel : Nat)"
	unused := strings.Repeat(", _", len(v.names))
	each := ""
	for _, name := range v.names {
		each += ", " + name
	}
	drive := func(name, step string) string {
		return fmt.Sprintf("\ndef %[1]s : Nat → %[2]s%[3]s\n  | 0%[4]s => .exhausted\n  | d+1%[5]s => %[6]s\n",
			name, types, v.out, unused, each, app(step, append(append([]string{par(name + " d")}, v.names...), "(d+1)")))
	}
	lemmas := []string{"invoke", "program", "Vergo.eval", "Vergo.value", "Vergo.Run.eval_check"}
	if v.p.catchesPanics() {
		lemmas = append(lemmas, "Vergo.Outcome.eval_bindOr")
	}
	for _, call := range v.calls {
		lemmas = append(lemmas, "← "+call.ns+".implementation_eq_interpreted")
	}
	extend, general := "", ""
	if names != "" {
		extend, general = "funext "+names+"\n      ", " generalizing "+names
	}
	equal := app("implementation", append(append([]string{}, v.names...), "fuel")) + " = " + app("interpreted", append(append([]string{}, v.names...), "fuel"))
	return define("invoke", inner, v.out, body) +
		drive("runRec", "invoke") +
		define("implementation", bind, v.out, app("runRec fuel", v.names)) +
		"\n-- Agreement certificate\n" +
		define("program", inner, "Vergo.Code "+v.out, code) +
		define("interpretInvocation", inner, v.out, "Vergo.eval "+par("program "+all)) +
		drive("interpretRec", "interpretInvocation") +
		define("interpreted", bind, v.out, app("interpretRec fuel", v.names)) +
		"def Agreement : Prop := " + forall(bind, equal) + "\n" +
		"set_option linter.unusedSimpArgs false in\n" +
		fmt.Sprintf("theorem invocation_valid%s : invoke %s = interpretInvocation %s := by\n  unfold interpretInvocation; simp only [%s] <;> rfl\n", inner, all, all, strings.Join(lemmas, ", ")) +
		fmt.Sprintf(`theorem recursion_valid (depth : Nat)%[1]s : %[2]s = %[3]s := by
  induction depth%[4]s with
  | zero => rfl
  | succ d ih =>
    have h : runRec d = interpretRec d := by
      %[5]sapply ih
    rw [runRec, h, invocation_valid]
    rfl
theorem validated : Agreement := by unfold Agreement; intros; exact recursion_valid ..
theorem implementation_eq_interpreted%[6]s : %[7]s := %[8]s
`, v.bind, app("runRec depth", v.names), app("interpretRec depth", v.names), general, extend, bind, equal, app("validated", append(append([]string{}, v.names...), "fuel")))
}
