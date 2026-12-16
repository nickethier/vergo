package core

import (
	"fmt"
	"slices"
	"strings"
)

func signedShiftCheck(e *Expr) bool {
	if e.Op != "<<" && e.Op != ">>" {
		return false
	}
	count := e.Args[1]
	return goInteger(count.Type, 64).signed && (count.Op != "const" || strings.HasPrefix(count.Value, "-"))
}

func divisionCheck(e *Expr) bool {
	return (e.Op == "/" || e.Op == "%") && (e.Args[1].Op != "const" || e.Args[1].Value == "0")
}

func mayPanic(p *Program) bool {
	var check func(*Node) bool
	check = func(n *Node) bool {
		if n == nil {
			return false
		}
		return n.Kind == "panic" || slices.ContainsFunc(n.Checks, func(e *Expr) bool {
			if e.Op == "substring" || e.Op == "read" || e.Op == "store" {
				return true
			}
			if signedShiftCheck(e) {
				_, safe := smallBound(p, e.Args[1])
				return !safe
			}
			return divisionCheck(e)
		}) || check(n.Yes) || check(n.No)
	}
	return check(p.Entry) || slices.ContainsFunc(p.Callees, mayPanic)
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

func (v *view) machineChecks(es []*Expr, body string) string {
	for _, e := range slices.Backward(es) {
		switch e.Op {
		case "substring":
			lo, hi := v.term(e.Args[1]), v.term(e.Args[2])
			body = branch("0 ≤ "+lo+" ∧ "+lo+" ≤ "+hi+" ∧ "+hi+" ≤ ("+v.term(e.Args[0])+".length : Int)", body, ".panic")
		case "read", "store":
			i := v.term(e.Args[1])
			length := v.term(e.Args[0]) + ".length"
			if c, ok := collectionType(e.Args[0].Type); ok && c.length >= 0 {
				length = fmt.Sprint(c.length)
			}
			body = branch("0 ≤ "+i+" ∧ "+i+" < ("+length+" : Int)", body, ".panic")
		case "+", "-", "*": // Machine integer arithmetic wraps.
		case "<<", ">>":
			if signedShiftCheck(e) {
				body = branch("0 ≤ "+v.term(e.Args[1]), body, ".panic")
			}
		case "call":
			call := v.calls[e.ID]
			if call.encoding == panicResult {
				args := make([]string, len(e.Args))
				for i, arg := range e.Args {
					args[i] = v.term(arg)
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

func (v *view) quoteMachineChecks(es []*Expr, code string) string {
	for _, e := range slices.Backward(es) {
		switch e.Op {
		case "substring":
			code = quoteChoice(fmt.Sprintf("0 ≤ %[1]s ∧ %[1]s ≤ %[2]s ∧ %[2]s ≤ (%[3]s.length : Int)", v.quotedTerm(e.Args[1]), v.quotedTerm(e.Args[2]), v.quotedTerm(e.Args[0])), code, quoteYield(".panic"))
		case "read", "store":
			i := v.quotedTerm(e.Args[1])
			length := v.quotedTerm(e.Args[0]) + ".length"
			if c, ok := collectionType(e.Args[0].Type); ok && c.length >= 0 {
				length = fmt.Sprint(c.length)
			}
			code = quoteChoice(fmt.Sprintf("0 ≤ %[1]s ∧ %[1]s < (%[2]s : Int)", i, length), code, quoteYield(".panic"))
		case "+", "-", "*": // Machine integer arithmetic wraps.
		case "<<", ">>":
			if signedShiftCheck(e) {
				code = quoteChoice("0 ≤ "+v.quotedTerm(e.Args[1]), code, quoteYield(".panic"))
			}
		case "call":
			call := v.calls[e.ID]
			if call.encoding == panicResult {
				args := make([]string, len(e.Args))
				for i, arg := range e.Args {
					args[i] = v.quotedTerm(arg)
				}
				code = fmt.Sprintf("(Vergo.Outcome.check (%s) (fun %s => %s) .panic)", app(call.ns+".interpreted", args), v.callBinding(e), code)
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
