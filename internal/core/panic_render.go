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
	return count.Type == "int" && (count.Op != "const" || strings.HasPrefix(count.Value, "-"))
}

func mayPanic(p *Program) bool {
	var check func(*Node) bool
	check = func(n *Node) bool {
		if n == nil {
			return false
		}
		return n.Kind == "panic" || slices.ContainsFunc(n.Checks, signedShiftCheck) || check(n.Yes) || check(n.No)
	}
	return check(p.Entry) || slices.ContainsFunc(p.Callees, mayPanic)
}

func (v *view) callBinding(e *Expr) string {
	if name, ok := v.callBindings[e]; ok {
		return name
	}
	name := fmt.Sprintf("bound%d", len(v.callBindings))
	v.callBindings[e] = name
	return name
}

func (v *view) machineChecks(es []*Expr, body string) string {
	for _, e := range slices.Backward(es) {
		switch e.Op {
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
			if e.Args[1].Op != "const" || e.Args[1].Value == "0" {
				v.reject("potential division by zero")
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
			if e.Args[1].Op != "const" || e.Args[1].Value == "0" {
				v.reject("potential division by zero")
			}
		default:
			v.reject("unsupported deferred operation " + e.Op)
		}
	}
	return code
}
