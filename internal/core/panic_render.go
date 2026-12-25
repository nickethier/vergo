package core

import (
	"fmt"
	"slices"
)

// catchesPanics reports whether p takes fuel and calls a function without a
// loop that can panic. Then p panics too.
func (p *Program) catchesPanics() bool {
	return p.takesFuel() && slices.ContainsFunc(p.Callees, func(q *Program) bool { return !q.takesFuel() && summarizeEffects(q).MayPanic })
}

func (v *view) callBinding(e *Expr) string {
	if name := v.acyclicCalls[e.Site]; name != "" {
		return name
	}
	if name := v.orderedCalls[e.Site]; name != "" {
		return name
	}
	if name, ok := v.callBindings[e.Site]; ok {
		return name
	}
	name := fmt.Sprintf("bound%d", len(v.callBindings))
	v.callBindings[e.Site] = name
	return name
}

// lengthOf renders the length of xs, the rendered form of e. An array has its
// length in its type.
func lengthOf(e *Expr, xs string) string {
	if c, ok := collectionType(e.Type); ok && c.length >= 0 {
		return fmt.Sprint(c.length)
	}
	return xs + ".length"
}

// longRun is the number of writes in a row after which a bounds check looks past
// them. The length stays the same, and each check would repeat every write.
const longRun = 2

// measured returns the slice whose length a bounds check of e can use.
func measured(e *Expr) *Expr {
	first, writes := e, 0
	for first.Op == "put" {
		first = first.Args[0]
		writes++
	}
	if writes < longRun {
		return e
	}
	return first
}

// substringGuard renders the condition under which slicing a string is safe.
func (v *view) substringGuard(e *Expr, render func(*Expr) string) string {
	if !v.signed && !v.machine {
		v.reject("a substring needs signed indexes")
	}
	return fmt.Sprintf("0 ≤ %[1]s ∧ %[1]s ≤ %[2]s ∧ %[2]s ≤ (%[3]s.length : Int)", render(e.Args[1]), render(e.Args[2]), render(e.Args[0]))
}

// makeGuard renders the condition under which make returns.
func makeGuard(e *Expr, render func(*Expr) string) string {
	return fmt.Sprintf("0 ≤ %[1]s ∧ %[1]s ≤ (%[2]s : Int)", render(e.Args[0]), render(e.Args[1]))
}

func (v *view) machineChecks(n *Node, body string) string {
	for i, e := range slices.Backward(n.Checks) {
		switch e.Op {
		case "append": // It cannot fail.
		case "truncate":
			body = branch(v.truncateGuard(e, v.term), body, ".panic")
		case "make":
			body = branch(makeGuard(e, v.term), body, ".panic")
		case "substring":
			body = branch(v.substringGuard(e, v.term), body, ".panic")
		case "read", "store", "put":
			i := v.term(e.Args[1])
			from := measured(e.Args[0])
			length := lengthOf(from, v.term(from))
			body = branch("0 ≤ "+i+" ∧ "+i+" < ("+length+" : Int)", body, ".panic")
		case "+", "-", "*": // Machine integer arithmetic wraps.
		case "<<", ">>":
			if signedShiftCheck(e) {
				body = branch("0 ≤ "+v.term(e.Args[1]), body, ".panic")
			}
		case "call":
			call := v.calls[e.ID]
			if call.encoding == panicResult || call.encoding == stepResult {
				args := make([]string, len(e.Args))
				for i, arg := range e.Args {
					args[i] = v.term(arg)
				}
				if call.encoding == stepResult {
					body = par("Vergo.Run.bind " + v.runCall(e, ".implementation", args) + " (fun " + v.callBinding(e) + " => " + body + ") .panic .exhausted")
					continue
				}
				if v.p.FailureState {
					body = par("Vergo.Outcome.bindOr " + par(app(call.ns+".implementation", args)) + " (fun " + v.callBinding(e) + " => " + body + ") " + failureTerm(n.OnFailure[i], v.term))
					continue
				}
				if v.encoding == stepResult {
					body = par("Vergo.Outcome.bindOr " + par(app(call.ns+".implementation", args)) + " (fun " + v.callBinding(e) + " => " + body + ") .panic")
					continue
				}
				body = par("Vergo.Outcome.bind " + par(app(call.ns+".implementation", args)) + " (fun " + v.callBinding(e) + " => " + body + ")")
			}
		case "/", "%":
			if divisionCheck(e) {
				body = branch(v.term(e.Args[1])+" ≠ 0", body, ".panic")
			}
		default:
			v.reject("unsupported deferred operation " + e.Op)
		}
	}
	return body
}

func (v *view) quoteMachineChecks(n *Node, code string) string {
	for i, e := range slices.Backward(n.Checks) {
		if v.closedIntegers && (e.Op == "/" || e.Op == "%" || e.Op == "<<" || e.Op == ">>") {
			if guard := v.integerGuard(e); guard != "" {
				code = quoteChoice(guard, code, quoteYield(".panic"))
			}
			continue
		}
		switch e.Op {
		case "append": // It cannot fail.
		case "truncate":
			code = quoteChoice(v.truncateGuard(e, v.quotedTerm), code, quoteYield(".panic"))
		case "make":
			code = quoteChoice(makeGuard(e, v.quotedTerm), code, quoteYield(".panic"))
		case "substring":
			code = quoteChoice(v.substringGuard(e, v.quotedTerm), code, quoteYield(".panic"))
		case "read", "store", "put":
			i := v.quotedTerm(e.Args[1])
			from := measured(e.Args[0])
			length := lengthOf(from, v.quotedTerm(from))
			code = quoteChoice(fmt.Sprintf("0 ≤ %[1]s ∧ %[1]s < (%[2]s : Int)", i, length), code, quoteYield(".panic"))
		case "+", "-", "*": // Machine integer arithmetic wraps.
		case "<<", ">>":
			if signedShiftCheck(e) {
				code = quoteChoice("0 ≤ "+v.quotedTerm(e.Args[1]), code, quoteYield(".panic"))
			}
		case "call":
			call := v.calls[e.ID]
			if call.encoding == panicResult || call.encoding == stepResult {
				args := make([]string, len(e.Args))
				for i, arg := range e.Args {
					args[i] = v.quotedTerm(arg)
				}
				if call.encoding == stepResult {
					code = "(Vergo.Run.check " + v.runCall(e, ".interpreted", args) + " (fun " + v.callBinding(e) + " => " + code + ") .panic .exhausted)"
					continue
				}
				failure := ".panic"
				if v.p.FailureState {
					failure = failureTerm(n.OnFailure[i], v.quotedTerm)
				}
				code = fmt.Sprintf("(Vergo.Outcome.check (%s) (fun %s => %s) %s)", app(call.ns+".interpreted", args), v.callBinding(e), code, failure)
			}
		case "/", "%":
			if divisionCheck(e) {
				code = quoteChoice(v.quotedTerm(e.Args[1])+" ≠ 0", code, quoteYield(".panic"))
			}
		default:
			v.reject("unsupported deferred operation " + e.Op)
		}
	}
	return code
}

func failureTerm(state []*Expr, render func(*Expr) string) string {
	values := make([]string, len(state))
	for i, e := range state {
		values[i] = render(e)
	}
	return par(".panic " + tuple(values))
}
