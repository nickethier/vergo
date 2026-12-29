package core

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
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
	return fmt.Sprintf("0 ≤ %[1]s ∧ %[1]s ≤ %[2]s ∧ %[2]s ≤ (%[3]s.length : Int)", render(e.Args[1]), render(e.Args[2]), v.stated(e.Args[0], render(e.Args[0])))
}

// makeGuard renders the condition under which make returns.
func makeGuard(e *Expr, render func(*Expr) string) string {
	return fmt.Sprintf("0 ≤ %[1]s ∧ %[1]s ≤ (%[2]s : Int)", render(e.Args[0]), render(e.Args[1]))
}

// machineGuard renders the condition under which the operation e, which is
// not a call, does not panic. It is empty if the operation cannot panic.
func (v *view) machineGuard(e *Expr, render func(*Expr) string) string {
	switch e.Op {
	case "append": // It cannot fail.
	case "truncate":
		return v.truncateGuard(e, render)
	case "make":
		return makeGuard(e, render)
	case "substring":
		return v.substringGuard(e, render)
	case "read", "store", "put":
		i := render(e.Args[1])
		from := measured(e.Args[0])
		return fmt.Sprintf("0 ≤ %[1]s ∧ %[1]s < (%[2]s : Int)", i, lengthOf(from, v.stated(from, render(from))))
	case "+", "-", "*": // Machine integer arithmetic wraps.
	case "<<", ">>":
		if signedShiftCheck(e) {
			return "0 ≤ " + render(e.Args[1])
		}
	case "/", "%":
		if divisionCheck(e) {
			return render(e.Args[1]) + " ≠ 0"
		}
	default:
		v.reject("unsupported deferred operation " + e.Op)
	}
	return ""
}

// guards collects the conditions of a block from its last check to its first,
// and puts them around the code that follows them.
type guards struct {
	skip  []bool // By check: a check that cannot fail here. Nil in a short block.
	tests []string
	wrap  func(test, code string) string
}

func (g *guards) add(i int, test, code string) string {
	if test == "" || g.skip != nil && g.skip[i] {
		return code
	}
	g.tests = append(g.tests, test)
	if g.skip == nil || len(g.tests) == testsPerBranch {
		return g.flush(code)
	}
	return code
}

func (g *guards) flush(code string) string {
	if len(g.tests) == 0 {
		return code
	}
	slices.Reverse(g.tests)
	code = g.wrap(strings.Join(g.tests, " ∧ "), code)
	g.tests = nil
	return code
}

const (
	// manyChecks is the number of checks in a block from which the model leaves
	// out checks that cannot fail and joins the others. With one branch for each
	// check, Lean reaches its limits in a function that writes 26 bytes in a row.
	manyChecks = 48
	// testsPerBranch keeps the joined conditions small for Lean.
	testsPerBranch = 8
)

func longBlock(n *Node) bool { return len(n.Checks) >= manyChecks }

// HasLongBlock reports whether p or a function that it calls has a block with
// many checks and no loop. Only a proof that goes step by step gets through it.
func (p *Program) HasLongBlock() bool {
	var long func(*Node) bool
	long = func(n *Node) bool { return n != nil && (longBlock(n) || long(n.Yes) || long(n.No)) }
	return long(p.Entry) && !p.genericLoop() || slices.ContainsFunc(p.Callees, (*Program).HasLongBlock)
}

// sureChecks reports which checks of a long block cannot fail: a constant index
// in an array, and a check that the block already did. It returns nil for a
// block whose checks all stay branches of their own.
func (v *view) sureChecks(n *Node) []bool {
	if !longBlock(n) || v.encoding != panicResult || v.p.FailureState || v.p.genericLoop() {
		return nil
	}
	sure := make([]bool, len(n.Checks))
	done := make(map[string]bool)
	for i, e := range n.Checks {
		switch e.Op {
		case "read", "store", "put":
			from := measured(e.Args[0])
			if c, ok := collectionType(from.Type); ok && c.length >= 0 && e.Args[1].Op == "const" {
				at, err := strconv.ParseInt(e.Args[1].Value, 10, 64)
				sure[i] = err == nil && 0 <= at && at < int64(c.length)
			}
			// Every kind of access has the same condition.
			key := checkKey(from) + checkKey(e.Args[1])
			sure[i] = sure[i] || done[key]
			done[key] = true
		}
	}
	return sure
}

func (v *view) machineChecks(n *Node, body string) string {
	tests := guards{skip: v.sureChecks(n), wrap: func(test, code string) string { return branch(test, code, ".panic") }}
	for i, e := range slices.Backward(n.Checks) {
		if e.Op != "call" {
			body = tests.add(i, v.machineGuard(e, v.term), body)
			continue
		}
		call := v.callABI(e)
		if call.encoding != panicResult && call.encoding != stepResult {
			continue
		}
		body = tests.flush(body)
		args := make([]string, len(e.Args))
		for i, arg := range e.Args {
			args[i] = v.term(arg)
		}
		next := " (fun " + v.callBinding(e) + " => " + body + ")"
		run := par(app(call.ns+".implementation", args))
		switch {
		case call.encoding == stepResult:
			body = par("Vergo.Run.bind " + v.runCall(e, ".implementation", args) + next + " .panic .exhausted")
		case v.p.FailureState:
			body = par("Vergo.Outcome.bindOr " + run + next + " " + failureTerm(n.OnFailure[i], v.term))
		case v.encoding == stepResult:
			body = par("Vergo.Outcome.bindOr " + run + next + " .panic")
		default:
			body = par("Vergo.Outcome.bind " + run + next)
		}
	}
	return tests.flush(body)
}

func (v *view) quoteMachineChecks(n *Node, code string) string {
	tests := guards{skip: v.sureChecks(n), wrap: func(test, code string) string { return quoteChoice(test, code, quoteYield(".panic")) }}
	for i, e := range slices.Backward(n.Checks) {
		if v.closedIntegers && (e.Op == "/" || e.Op == "%" || e.Op == "<<" || e.Op == ">>") {
			code = tests.add(i, v.integerGuard(e), code)
			continue
		}
		if e.Op != "call" {
			code = tests.add(i, v.machineGuard(e, v.quotedTerm), code)
			continue
		}
		call := v.callABI(e)
		if call.encoding != panicResult && call.encoding != stepResult {
			continue
		}
		code = tests.flush(code)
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
	return tests.flush(code)
}

func failureTerm(state []*Expr, render func(*Expr) string) string {
	values := make([]string, len(state))
	for i, e := range state {
		values[i] = render(e)
	}
	return par(".panic " + tuple(values))
}
