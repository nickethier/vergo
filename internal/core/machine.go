package core

import (
	"fmt"
	"go/token"
	"slices"
	"strings"
)

// TransitionNamespace names the model emitted for a selected value method.
func TransitionNamespace(p *Program) string {
	_, method, _ := strings.Cut(p.Function, ".")
	return "T_" + method
}

// RenderMachine shares the record table and interpreter across independent roots.
// No synthetic Go caller is needed. Dispatch is defined over the selected events.
func RenderMachine(roots []*Program) (string, error) {
	body, _, _, err := RenderMachineWithInterfaces(roots)
	return body, err
}

// RenderMachineWithInterfaces also describes the dispatcher and each transition.
func RenderMachineWithInterfaces(roots []*Program) (string, RenderInterface, []RenderInterface, error) {
	if len(roots) == 0 {
		return "", RenderInterface{}, nil, fmt.Errorf("empty machine")
	}
	seen := map[string]bool{}
	check := validation{records: map[string]Record{}, remaining: maxIRSize}
	var receiver string
	for i, p := range roots {
		if err := check.program(p); err != nil {
			return "", RenderInterface{}, nil, err
		}
		name, m, ok := strings.Cut(p.Function, ".")
		if !ok || !token.IsIdentifier(m) || len(p.Inputs) == 0 || name == "" || p.Records[p.Inputs[0]].Name != name || seen[m] {
			return "", RenderInterface{}, nil, fmt.Errorf("%s: expected a distinct struct value method", p.Function)
		}
		seen[m] = true
		if i == 0 {
			receiver = p.Inputs[0]
		}
		if p.Package != roots[0].Package || p.Bits != roots[0].Bits || p.Inputs[0] != receiver || (!slices.Equal(p.Results, []string{receiver}) && !slices.Equal(p.Results, []string{receiver, "bool"})) {
			return "", RenderInterface{}, nil, fmt.Errorf("%s: machine methods must share a receiver and return it with an optional bool", p.Function)
		}
	}
	table, decls := recordLayout(&Program{Bits: roots[0].Bits, Callees: roots}, autoProjection)
	plans := make([]*renderPlan, 0, len(roots))
	// Event payloads share a scope with these names in the dispatcher.
	scope := []string{"s", "e", "r", "h", "I", "State", "Event", "Word", "dispatch", "quoted"}
	for _, p := range roots {
		_, method, _ := strings.Cut(p.Function, ".")
		scope = append(scope, TransitionNamespace(p), "on_"+method, "h_"+method)
	}
	for _, p := range roots {
		plan, err := planUnit(p, "Machine."+TransitionNamespace(p)+".", planPolicy{records: table, machine: true, goNames: true, scope: scope})
		if err != nil {
			return "", RenderInterface{}, nil, err
		}
		if plan.layout.encoding != directResult {
			return "", RenderInterface{}, nil, fmt.Errorf("%s: machine transitions must return a state", p.Function)
		}
		plans = append(plans, plan)
	}
	var b, events, exec, quoted, agreement, premises, cases strings.Builder
	b.WriteString(interpreterFor(plans...) + "\n" + decls + "namespace Machine\n")
	fmt.Fprintf(&b, "abbrev State := %s\nabbrev Word := BitVec %d\n", table[receiver].name, roots[0].Bits)
	interfaces := make([]RenderInterface, 0, len(plans))
	for _, plan := range plans {
		p := plan.layout.p
		_, method, _ := strings.Cut(p.Function, ".")
		ns := TransitionNamespace(p)
		ctor := "on_" + method
		body, v, err := emitUnit(plan)
		if err != nil {
			return "", RenderInterface{}, nil, err
		}
		interfaces = append(interfaces, v.emitted)
		fmt.Fprintf(&b, "namespace %s\n%s\nend %s\n", ns, body, ns)
		payload := v.names[1:]
		fmt.Fprintf(&events, "  | %s%s\n", ctor, bindTypes(payload, v.types(p.Inputs[1:])))
		args := append([]string{"s"}, payload...)
		call := func(fn string) string { return app(ns+"."+fn, args) }
		arm := "  | ." + app(ctor, payload) + " => "
		observe := func(fn string) string {
			if len(p.Results) == 1 {
				return "(" + call(fn) + ", none)"
			}
			return "let r := " + call(fn) + "; (r.1, some r.2)"
		}
		exec.WriteString(arm + observe("implementation") + "\n")
		quoted.WriteString(arm + observe("interpreted") + "\n")
		pat := app(ctor, payload)
		fmt.Fprintf(&agreement, "  | %s => simp only [Machine.dispatch, Machine.quoted]; rw [Machine.%s]\n", pat, call("validated"))
		next := par(call("implementation"))
		if len(p.Results) == 2 {
			next += ".1"
		}
		fmt.Fprintf(&premises, "    (h_%s : ∀ (s : State)%s, I s → I %s)\n", method, bindTypes(payload, v.types(p.Inputs[1:])), next)
		fmt.Fprintf(&cases, "  | %s => exact %s h\n", pat, app("h_"+method, args))
	}
	b.WriteString("inductive Event where\n" + events.String() + "  deriving Repr, DecidableEq\n")
	state := interfaces[0].Binders[0].Value
	state.LeanType = "State"
	dispatch := RenderInterface{
		Function: "Machine.dispatch", Declaration: "def dispatch (s : State) : Event → State × Option Bool",
		Adapter: "machine-dispatch", Bits: roots[0].Bits, LeanResult: "Event → State × Option Bool",
		Binders: []RenderBinder{{Name: "s", Value: state}},
		Results: []RenderValue{state, {GoType: "bool", LeanType: "Option Bool"}},
	}
	b.WriteString(dispatch.Declaration + "\n" + exec.String())
	b.WriteString("def step (s : State) (e : Event) : State := (dispatch s e).1\n")
	b.WriteString("theorem preserve {I : State → Prop}\n" + premises.String() + "    : ∀ s e, I s → I (step s e) := by\n  intro s e h\n  cases e with\n" + cases.String())
	b.WriteString("\n-- Agreement certificate\ndef quoted (s : State) : Event → State × Option Bool\n" + quoted.String() + "end Machine\n")
	b.WriteString("def Agreement : Prop := ∀ s e, Machine.dispatch s e = Machine.quoted s e\ntheorem validated : Agreement := by\n  intro s e\n  cases e with\n" + agreement.String())
	return b.String(), dispatch, interfaces, nil
}
