package core

import (
	"fmt"
	"slices"
	"strings"
)

func branch(test, a, b string) string {
	return "(if " + test + " then " + a + " else " + b + ")"
}

func (v *view) memoryPanic(values []string) string {
	if v.p.genericLoop() {
		return par(app(".panic", values))
	}
	return par(".panic " + tuple(values))
}

func (v *view) result(n *Node) string {
	values := []string{}
	for _, e := range n.Values {
		values = append(values, v.term(e))
	}
	if n.Kind == "jump" {
		return par(app(fmt.Sprintf("block%d", n.Target), append(slices.Clone(v.names), values...)))
	}
	if n.Kind == "next" {
		if len(values) < len(v.slots) {
			values = append(values, "0")
		}
		return par(".next " + strings.Join(values, " "))
	}
	if n.Kind == "nilFault" {
		return "(Vergo.Failure.mk .nilPointer none " + tuple(values) + ")"
	}
	if n.Kind == "propagate" {
		call := n.Checks[len(n.Checks)-1]
		var args []string
		for _, e := range call.Args {
			args = append(args, v.term(e))
		}
		failure := app(v.calls[call.ID].ns+".implementation", args)
		return par("let failed := " + failure + "; " + v.memoryPanic(values))
	}
	if n.Kind == "panic" {
		if v.p.FailureState {
			return v.memoryPanic(values)
		}
		if v.acyclicCalls != nil {
			return "none"
		}
		if v.encoding != stepResult && v.encoding != panicResult {
			v.reject("panic outcome unavailable")
		}
		return ".panic"
	}
	switch v.encoding {
	case scalarResult:
		x := values[0]
		if v.p.Results[0] == "bool" {
			return par(".flag " + x)
		}
		return par(".number " + x)
	case directResult:
		return tuple(values)
	case panicResult:
		return par(".done " + tuple(values))
	case stepResult:
		if v.p.genericLoop() {
			return par(app(".done", values))
		}
		x := values[0]
		if v.p.Results[0] == "bool" {
			if n.Values[0].Op == "const" {
				if x == "true" {
					x = "1"
				} else {
					x = "0"
				}
			} else {
				x = par("if " + v.relation(n.Values[0]) + " then 1 else 0")
			}
		} else if !v.signed && n.Values[0].Op != "const" {
			x = par("Int.ofNat " + x)
		}
		return par(".done " + x)
	case optionalResult:
		if v.p.Step == nil {
			return par("some " + tuple(values))
		}
		return par(".done " + strings.Join(values, " "))
	}
	panic("unknown result encoding")
}

// Build guards and partial calls in instruction order, so an expression
// cannot observe a call result before that call has succeeded.
func (v *view) acyclicChecks(es []*Expr, body string) string {
	for _, e := range slices.Backward(es) {
		var guard string
		switch e.Op {
		case "call":
			if v.calls[e.ID].encoding != directResult {
				args := make([]string, len(e.Args))
				for i, a := range e.Args {
					args[i] = v.term(a)
				}
				call := app(v.calls[e.ID].ns+".implementation", args)
				body = bindPartial(v.calls[e.ID].encoding, call, "none", v.acyclicCalls[e.Site], body)
			}
		case "read":
			i, xs := v.term(e.Args[1]), v.term(e.Args[0])
			guard = "0 ≤ " + i + " ∧ " + i + " < (" + xs + ".length : Int)"
		case "<<", ">>":
			if signedShiftCheck(e) {
				guard = "0 ≤ " + v.term(e.Args[1])
			}
		case "+", "-", "*", "/", "%":
			if !v.wrapInt() && e.Type == "int" && e.Op != "%" {
				x := v.term(e)
				guard = "-indexLimit ≤ " + x + " ∧ " + x + " < indexLimit"
			}
			if divisionCheck(e) {
				if guard != "" {
					guard = " ∧ " + guard
				}
				guard = v.term(e.Args[1]) + " ≠ 0" + guard
			}
		default:
			v.reject("unsupported checked index operation " + e.Op)
		}
		if guard != "" {
			v.emitted.Guards = append(v.emitted.Guards, guard)
			body = branch(guard, body, "none")
		}
	}
	return body
}

func bindPartial(encoding resultEncoding, call, failure, name, body string) string {
	if encoding == panicResult {
		call = "Vergo.Outcome.toOption " + par(call)
	}
	return par("Option.elim " + par(call) + " " + failure + " (fun " + name + " => " + body + ")")
}

func (v *view) node(n *Node) string {
	var r string
	if n.Kind == "branch" {
		cond := v.relation(n.Cond)
		yes, no := v.node(n.Yes), v.node(n.No)
		r = branch(cond, yes, no)
	} else {
		r = v.result(n)
	}
	if v.p.genericLoop() && v.p.Writable {
		for _, e := range slices.Backward(n.Checks) {
			if e.Op == "read" || e.Op == "store" {
				xs, i := v.term(e.Args[0]), v.term(e.Args[1])
				r = branch("0 ≤ "+i+" ∧ "+i+" < ("+xs+".length : Int)", r, par(".panic "+xs))
			}
		}
		return r
	}
	if v.encoding == panicResult {
		return v.machineChecks(n, r)
	}
	if v.acyclicCalls != nil {
		return v.acyclicChecks(n.Checks, r)
	}
	if v.orderedCalls != nil {
		invalid := ".invalid"
		if v.p.Step == nil {
			invalid = "none"
		}
		end := len(n.Checks)
		for i, e := range slices.Backward(n.Checks) {
			if name := v.orderedCalls[e.Site]; e.Op == "call" && name != "" {
				r = v.nodeChecks(n.Checks[i+1:end], r)
				args := make([]string, len(e.Args))
				for j, a := range e.Args {
					args[j] = v.term(a)
				}
				fn := "recur"
				if e.ID != selfCallee {
					fn = v.calls[e.ID].ns + ".implementation"
				}
				r = bindPartial(v.callABI(e).encoding, app(fn, args), invalid, name, r)
				end = i
			}
		}
		return v.nodeChecks(n.Checks[:end], r)
	}
	return v.nodeChecks(n.Checks, r)
}

func (v *view) nodeChecks(es []*Expr, r string) string {
	var guards []string
	var binding string
	var partialKind resultEncoding
	for _, e := range es {
		switch e.Op {
		case "call":
			call := v.calls[e.ID]
			if call.encoding == directResult {
				continue
			}
			if binding != "" {
				v.reject("multiple partial calls in one block")
			}
			partialKind = call.encoding
			v.bindingProof = call.ns + ".validated"
			if partialKind == stepResult {
				v.bindingProof += ".2.2.2"
			}
			args := make([]string, len(e.Args))
			for i, a := range e.Args {
				args[i] = v.term(a)
			}
			if call.padding {
				args[0] += " []"
			}
			binding = app(call.ns+".implementation", args)
		case "read", "store":
			i, x := v.term(e.Args[1]), v.term(e.Args[0])
			if v.signed {
				guards = append(guards, "0 ≤ "+i+" ∧ "+i+" < ("+x+".length : Int)")
			} else {
				guards = append(guards, i+" < "+x+".length")
			}
		case "<<", ">>":
			if _, ok := smallBound(v.p, e.Args[1]); !ok && signedShiftCheck(e) {
				guards = append(guards, "0 ≤ "+v.term(e.Args[1]))
			}
		case "+":
			if v.wrapInt() {
				continue
			}
			if v.mixed {
				if _, ok := smallBound(v.p, e); !ok {
					x := v.term(e)
					guards = append(guards, "-indexLimit ≤ "+x+" ∧ "+x+" < indexLimit")
				}
				continue
			}
			if v.machine {
				continue
			}
			if v.mid != nil {
				if s, _, ok := wordSum(v.mid); ok && checkKey(s) == checkKey(e) {
					continue
				}
			}
			g := v.term(e) + " < indexLimit"
			if v.signed && (e.Args[1].Op != "const" || strings.HasPrefix(e.Args[1].Value, "-")) {
				g = "-indexLimit ≤ " + v.term(e) + " ∧ " + g
			}
			if v.encoding == stepResult && !v.signed {
				guards = append([]string{g}, guards...)
			} else {
				guards = append(guards, g)
			}
		case "*":
			if v.machine || v.wrapInt() {
				continue
			}
			if !v.signed {
				v.reject("unsupported int multiplication")
			}
			product := v.term(e)
			guards = append(guards, "-indexLimit ≤ "+product+" ∧ "+product+" < indexLimit")
		case "-":
			if v.machine || v.wrapInt() {
				continue
			}
			if v.signed {
				// len(xs)-1 is always representable. An arbitrary signed
				// loop slot may already be at the minimum machine int.
				if e.Args[1].Op != "const" || e.Args[1].Value != "1" {
					delta := v.term(e)
					guards = append(guards, "-indexLimit ≤ "+delta+" ∧ "+delta+" < indexLimit")
				} else if e.Args[0].Op != "len" {
					guards = append(guards, "-indexLimit ≤ "+v.term(e))
				}
			} else {
				guards = append(guards, v.term(e.Args[1])+" ≤ "+v.term(e.Args[0]))
			}
		case "/", "%":
			if e.Args[1].Op == "const" && e.Args[1].Value != "0" {
				continue
			}
			y := v.term(e.Args[1])
			if v.encoding == directResult {
				v.reject("potential division by zero in a total value function")
			} else if v.encoding == scalarResult {
				r = branch(y+" = 0", ".divideByZero", r)
			} else {
				guards = append(guards, y+" ≠ 0")
			}
		default:
			v.reject("unsupported deferred operation " + e.Op)
		}
	}
	if !v.p.genericLoop() {
		v.emitted.Guards = append(v.emitted.Guards, guards...)
	}
	if len(guards) > 0 && (v.encoding == directResult || v.encoding == scalarResult) {
		v.reject("no invalid outcome for guarded computation")
	}
	failure := ".invalid"
	if v.p.genericLoop() {
		failure = ".panic"
	}
	if v.encoding == optionalResult && v.p.Step == nil {
		failure = "none"
	}
	if v.signed {
		for i := len(guards) - 1; i >= 0; i-- {
			r = branch(guards[i], r, failure)
		}
	} else if len(guards) > 0 {
		r = branch(strings.Join(guards, " ∧ "), r, failure)
	}
	if binding != "" {
		v.binding = binding
		if partialKind == optionalResult {
			r = "(match " + binding + " with | none => .invalid | some bound => " + r + ")"
		} else {
			r = "(match " + binding + " with | .done bound => " + r + " | .panic => .panic | .exhausted => .exhausted | _ => .invalid)"
		}
	}
	return r
}
