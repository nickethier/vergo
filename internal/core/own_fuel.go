package core

import (
	_ "embed"
	"errors"
	"fmt"
	"slices"
	"strings"
)

//go:embed Fuel.lean
var fuelSupport string

// The model of a function with a loop takes fuel, one unit for each visit of
// the loop header. A function that calls it has to provide that fuel. In the
// simplest case, a single call from the root, both share one budget and
// projectLoopCall merges them into one loop. Otherwise every call starts with
// as much fuel as the caller got (OwnFuel). A call that runs out of fuel makes
// its caller run out too, so more fuel never changes a result.

// takesFuel reports whether the model of p has a fuel argument.
func (p *Program) takesFuel() bool { return p.genericLoop() || p.OwnFuel }

// Loops reports whether a proof about p has to deal with loops, its own or those
// of functions that it calls.
func (p *Program) Loops() bool { return p.takesFuel() && !p.HasUnwind() }

// giveOwnFuel changes every caller of a loop below and including p to OwnFuel.
// It reports whether p takes fuel.
func (p *Program) giveOwnFuel() bool {
	calls := p.callsItself()
	for _, q := range p.Callees {
		calls = q.giveOwnFuel() || calls
	}
	if calls {
		p.OwnFuel = true
		p.InlinedLoop = ""
		if p.programStores() {
			p.Entry.ReceiverStores, p.ReceiverStores = p.ReceiverStores, nil
			p.Version = wireVersion(branchStores)
		}
		if p.locations.forwarded {
			p.TypeArgs = nil
		}
	}
	return p.takesFuel()
}

// knownLoops are the functions whose results the rule prover knows without
// looking at their loops, by package.
var knownLoops = map[string][]string{
	"strings": {"Join", "Repeat", "Replace", "ToLower", "ToUpper"},
	"path":    {"Clean"},
	// path/filepath calls the functions of this package.
	"internal/filepathlite": {"Clean"},
}

// keepKnownLoop gives the only loop that a rule runs its own fuel if it is in
// one of knownLoops. Merged into the rule, it would no longer be recognizable.
// It changes nothing if the calls do not allow that.
func (p *Program) keepKnownLoop() {
	var merged []*Program
	known := false
	for q := p; q != nil && !known; q = q.sharedCallee() {
		if q.programStores() {
			return
		}
		merged = append(merged, q)
		known = q.Bits == 64 && slices.Contains(knownLoops[q.Package], q.Function)
	}
	if !known {
		return
	}
	before := make([]Program, len(merged))
	for i, q := range merged {
		before[i] = *q
	}
	p.giveOwnFuel()
	if Validate(p) != nil || p.tooLarge() != "" {
		for i, q := range merged {
			*q = before[i]
		}
	}
}

var errOwnFuel = errors.New("own fuel")

// maxFueledSize is the largest number of operations, counted once for each use,
// that Lean checks within its default limits. ParseUint in strconv for a base
// that is an input has over 3,300, and Lean gives up on it after a minute.
const maxFueledSize = 2500

// tooLarge names a function with a loop below and including p whose model is
// larger than that. Only functions that no version accepted before get here.
func (p *Program) tooLarge() string {
	for _, q := range p.Callees {
		if name := q.tooLarge(); name != "" {
			return name
		}
	}
	for _, n := range []*Node{p.Entry, p.Step} {
		if p.Step != nil && n.size() > maxFueledSize {
			return p.Package + "." + p.Function
		}
	}
	return ""
}

// size counts the operations below n, and gives up above the limit.
func (n *Node) size() (total int) {
	var expr func(*Expr)
	expr = func(e *Expr) {
		if total++; e == nil || total > maxFueledSize {
			return
		}
		args := e.Args
		if e.Op == "lookup" {
			args = args[:1] // The entries are constants, in a table of their own.
		}
		for _, x := range args {
			expr(x)
		}
	}
	var walk func(*Node)
	walk = func(n *Node) {
		if n == nil || total > maxFueledSize {
			return
		}
		for _, x := range n.Checks {
			expr(x)
		}
		expr(n.Cond)
		for _, x := range n.Values {
			expr(x)
		}
		walk(n.Yes)
		walk(n.No)
	}
	walk(n)
	return total
}

// validateOwnFuel checks the calls of a program whose callees start with their
// own fuel. Both sides only compute values. Nothing is left half done when a
// call panics or runs out of fuel. The callees must be valid already.
func (p *Program) validateOwnFuel() error {
	switch c := p.capabilities() &^ receiverReader; c {
	case valueIR, explicitFuel | loopControl, explicitFuel | loopControl | receiverWriter, branchStores, branchStores | receiverWriter, explicitFuel | branchStores | loopControl:
	default:
		return fmt.Errorf("%w requires a function on values", errOwnFuel)
	}
	if len(p.Blocks) != 0 || !p.callsItself() && !slices.ContainsFunc(p.Callees, (*Program).takesFuel) {
		return fmt.Errorf("%w without a call to a loop", errOwnFuel)
	}
	if !p.returnsValues() {
		return fmt.Errorf("%w requires results that are values", errOwnFuel)
	}
	for i, q := range p.Callees {
		s := summarizeEffects(q)
		c := q.capabilities()
		// The state of a struct is a value too. validateReceiverWrites and
		// validateLocalStructs follow it through the calls.
		method := (p.WritableReceiver || p.localStructs()) && q.receiverMethod() || p.localStructs() && len(q.NewResults) != 0
		if !method && !q.localStructs() && (c != valueIR && c != explicitFuel|loopControl || s.WritesMemory && !q.writesOwnStructs()) || s.MayExhaust != q.takesFuel() ||
			!q.returnsValues() {
			return fmt.Errorf("%w: callee %d: unsupported call beside a loop", errOwnFuel, i)
		}
	}
	return nil
}

// writesOwnStructs reports whether every write below and including p goes to a
// struct of the function that makes it, or of one that calls it from there.
// Then p computes a value.
func (p *Program) writesOwnStructs() bool {
	if p.localStructs() {
		return true
	}
	if c := p.capabilities(); c != valueIR && c != explicitFuel|loopControl {
		return false
	}
	return !slices.ContainsFunc(p.Callees, func(q *Program) bool { return summarizeEffects(q).WritesMemory && !q.writesOwnStructs() })
}

// returnsValues reports whether p returns only values. A map is one, because the
// caller cannot write to it. Its records must be valid.
func (p *Program) returnsValues() bool {
	return !slices.ContainsFunc(p.Results, func(t string) bool { return !p.readableValue(t) })
}

// plainValue reports whether t is a scalar, a string, an error, a slice of values
// or a struct of those. It can have fields without a model, because nothing in the
// call graph reads them. Two copies of a slice can share memory, which
// checkOwnedSlices looks at.
func (p *Program) plainValue(t string) bool {
	r, record := p.Records[t]
	if r.Linked {
		return true // validateLinked allows nothing else in a node
	}
	if r.Pointer {
		t = r.Fields[pointerValue].Type
		r, record = p.Records[t]
	}
	return carried(t) || t == errorFlag || isSequence(t) || isArray(t) ||
		record && !slices.ContainsFunc(r.Fields, func(f Field) bool { return !p.plainValue(f.Type) })
}

// readableValue is plainValue for an argument, which can also be a map or hold
// one, because nothing writes to it.
func (p *Program) readableValue(t string) bool {
	r, record := p.Records[t]
	return p.plainValue(t) || isMap(t) ||
		record && !slices.ContainsFunc(r.Fields, func(f Field) bool { return !p.readableValue(f.Type) })
}

// bindsCalls reports whether the checks of p bind the results of its calls in
// the order that Go makes them.
func (p *Program) bindsCalls() bool { return p.OwnFuel || p.catchesPanics() }

// fuelName is the name of the fuel that a call in p starts with. A loop counts
// down its own fuel, so its steps get the original amount as another argument.
func (v *view) fuelName() string {
	if v.p.Step == nil {
		return "fuel"
	}
	return "budget"
}

// runCall renders the call e to a function that takes fuel, given the form of
// the callee and its arguments.
func (v *view) runCall(e *Expr, form string, args []string) string {
	if e.ID == selfCallee {
		return par("ranSelf " + par(app("recur", args)))
	}
	args = append(slices.Clone(args), v.fuelName())
	return par(fmt.Sprintf("ran%d %s", e.ID, par(app(v.calls[e.ID].ns+form, args))))
}

// renderRuns declares how the results of each callee that takes fuel become
// values of Vergo.Run. A callee never returns its remaining constructors.
func (v *view) renderRuns() string {
	if !v.p.OwnFuel {
		return ""
	}
	var b strings.Builder
	declare := func(name, step string, types []string) {
		t, names := strings.Join(types, " × "), numbered("r", len(types))
		if len(types) == 0 {
			t = "Unit"
		}
		fmt.Fprintf(&b, "\ndef %s : %s → Vergo.Run %s\n  | %s => .done %s\n  | .panic => .panic\n  | _ => .exhausted\n",
			name, step, par(t), app(".done", names), tuple(names))
	}
	for i, call := range v.calls {
		if call.encoding == stepResult {
			types := make([]string, len(call.boundary.Results))
			for j, r := range call.boundary.Results {
				types[j] = r.LeanType
			}
			declare(fmt.Sprintf("ran%d", i), call.ns+".Step", types)
		}
	}
	if v.p.callsItself() {
		declare("ranSelf", "Step", v.resultTypes)
	}
	return b.String()
}

// renderFueled renders a function without a loop that calls one.
func (v *view) renderFueled(body, code string) string {
	if v.p.callsItself() {
		return v.renderSelfCalls(body, code)
	}
	bind, names := v.bind+" (fuel : Nat)", append(slices.Clone(v.names), "fuel")
	equal := app("implementation", names) + " = " + app("interpreted", names)
	lemmas := []string{"implementation", "interpreted", "program", "Vergo.eval", "Vergo.value", "Vergo.Run.eval_check"}
	if v.p.catchesPanics() {
		lemmas = append(lemmas, "Vergo.Outcome.eval_bindOr")
	}
	for _, call := range v.calls {
		lemmas = append(lemmas, "← "+call.ns+".implementation_eq_interpreted")
	}
	return define("implementation", bind, v.out, body) +
		"\n-- Agreement certificate\n" +
		define("program", bind, "Vergo.Code "+v.out, code) +
		define("interpreted", bind, v.out, "Vergo.eval "+par(app("program", names))) +
		"def Agreement : Prop := " + forall(bind, equal) + "\n" +
		"set_option linter.unusedSimpArgs false in\n" +
		"theorem validated : Agreement := by unfold Agreement; intros; simp only [" + strings.Join(lemmas, ", ") + "] <;> rfl\n" +
		fmt.Sprintf("theorem implementation_eq_interpreted%s : %s := %s\n", bind, equal, app("validated", names))
}
