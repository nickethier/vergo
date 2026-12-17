package core

import (
	"fmt"
	"slices"
	"strings"
)

// quoteNode builds interpreter code directly from a checked IR block.
func (v *view) quoteNode(n *Node) string {
	// A continuation has its own parameter names. Equal operand text in
	// another block must not change how this block treats a word sum.
	if len(v.p.Blocks) > 0 {
		return v.quoteBlock(n, quotedWordSums(n))
	}
	return v.quoteBlock(n, quotedWordSums(v.p.Entry, v.p.Step))
}

func (v *view) quoteBlock(n *Node, wrapped map[string]bool) string {
	var code string
	if n.Kind == "branch" {
		code = quoteChoice(v.quoteTest(n.Cond), v.quoteBlock(n.Yes, wrapped), v.quoteBlock(n.No, wrapped))
	} else if n.Kind == "jump" {
		args := slices.Clone(v.names)
		for _, e := range n.Values {
			args = append(args, v.quotedTerm(e))
		}
		code = par(app(fmt.Sprintf("code%d", n.Target), args))
	} else {
		code = quoteYield(v.quoteExit(n))
	}
	if v.p.genericLoop() && v.p.Writable {
		for _, e := range slices.Backward(n.Checks) {
			if e.Op == "read" || e.Op == "store" {
				xs, i := v.quotedTerm(e.Args[0]), v.quotedTerm(e.Args[1])
				code = quoteChoice(fmt.Sprintf("0 ≤ %[1]s ∧ %[1]s < (%[2]s.length : Int)", i, xs), code, quoteYield(par(".panic "+xs)))
			}
		}
		return code
	}
	if v.encoding == panicResult {
		return v.quoteMachineChecks(n, code)
	}
	if v.acyclicCalls != nil {
		return v.quoteAcyclicChecks(n.Checks, code)
	}
	if v.orderedCalls != nil {
		// Accumulate instructions until a binding, then put the remaining
		// block inside its continuation.
		return v.quoteOrdered(n.Checks, wrapped, code)
	}
	return v.quoteChecked(n.Checks, wrapped, code)
}

func (v *view) quoteOrdered(es []*Expr, wrapped map[string]bool, code string) string {
	for i, e := range es {
		if e.Op == "call" && v.orderedCalls[e.Site] != "" {
			continuation := v.quoteOrdered(es[i+1:], wrapped, code)
			return v.quoteChecked(es[:i], wrapped, v.quoteCall(e, continuation))
		}
	}
	return v.quoteChecked(es, wrapped, code)
}

func (v *view) quoteChecked(es []*Expr, wrapped map[string]bool, code string) string {
	checks := v.quoteChecks(es, wrapped)
	for _, zero := range checks.divisionFaults {
		code = quoteChoice(zero, quoteYield(".divideByZero"), code)
	}
	invalid := quoteYield(".invalid")
	if v.p.genericLoop() {
		invalid = quoteYield(".panic")
	}
	if v.encoding == optionalResult && v.p.Step == nil {
		invalid = quoteYield("none")
	}
	if len(checks.guards) != 0 {
		if v.signed {
			for _, guard := range slices.Backward(checks.guards) {
				code = quoteChoice(guard, code, invalid)
			}
		} else {
			code = quoteChoice(strings.Join(checks.guards, " ∧ "), code, invalid)
		}
	}
	if checks.call == nil {
		return code
	}
	return v.quoteCall(checks.call, code)
}

func (v *view) quoteAcyclicChecks(es []*Expr, code string) string {
	failure := quoteYield("none")
	for _, e := range slices.Backward(es) {
		switch e.Op {
		case "call":
			abi := v.calls[e.ID]
			if abi.encoding != directResult {
				args := make([]string, len(e.Args))
				for i, arg := range e.Args {
					args[i] = v.quotedTerm(arg)
				}
				call := app(abi.ns+".interpreted", args)
				code = quoteBindPartial(abi.encoding, call, "none", v.acyclicCalls[e.Site], code)
			}
		case "read":
			xs, i := v.quotedTerm(e.Args[0]), v.quotedTerm(e.Args[1])
			code = quoteChoice(fmt.Sprintf("0 ≤ %[1]s ∧ %[1]s < (%[2]s.length : Int)", i, xs), code, failure)
		case "<<", ">>":
			if signedShiftCheck(e) {
				code = quoteChoice("0 ≤ "+v.quotedTerm(e.Args[1]), code, failure)
			}
		case "+", "-", "*", "/", "%":
			if v.wrapInt() || e.Type != "int" || e.Op == "%" {
				if divisionCheck(e) {
					code = quoteChoice(v.quotedTerm(e.Args[1])+" ≠ 0", code, failure)
				}
				continue
			}
			x := v.quotedTerm(e)
			guard := fmt.Sprintf("-indexLimit ≤ %[1]s ∧ %[1]s < indexLimit", x)
			if e.Op == "/" && (e.Args[1].Op != "const" || e.Args[1].Value == "0") {
				guard = fmt.Sprintf("%s ≠ 0 ∧ %s", v.quotedTerm(e.Args[1]), guard)
			}
			code = quoteChoice(guard, code, failure)
		default:
			v.reject("unquotable checked index operation " + e.Op)
		}
	}
	return code
}

func quoteBindPartial(encoding resultEncoding, call, failure, name, code string) string {
	if encoding == panicResult {
		call = fmt.Sprintf("Vergo.Outcome.toOption (%s)", call)
	}
	return fmt.Sprintf("(.bindOption %s %s (fun %s => %s))", par(call), quoteYield(failure), name, code)
}

func quoteYield(value string) string {
	return fmt.Sprintf("(.yield %s)", value)
}

func quoteChoice(test, yes, no string) string {
	return fmt.Sprintf("(.branch (%s) %s %s)", test, yes, no)
}

func (v *view) quoteTest(e *Expr) string {
	// The branch expects Prop. Pin curried calls to Bool before coercion.
	if e.Op == "call" && e.Type == "bool" && len(e.Args) > 2 {
		return v.quotedTerm(e) + " : Bool"
	}
	var relation string
	switch e.Op {
	case "==":
		relation = "="
	case "!=":
		relation = "≠"
	case "<", ">":
		relation = e.Op
	case "<=":
		relation = "≤"
	case ">=":
		relation = "≥"
	default:
		return v.quotedTerm(e)
	}
	return fmt.Sprintf("%s %s %s", v.quotedTerm(e.Args[0]), relation, v.quotedTerm(e.Args[1]))
}

func (v *view) quoteExit(n *Node) string {
	if n.Kind == "nilFault" {
		return "⟨.nilPointer, none, (" + v.quotedTerm(n.Values[0]) + ", " + v.quotedTerm(n.Values[1]) + ")⟩"
	}
	if n.Kind == "propagate" {
		call := n.Checks[len(n.Checks)-1]
		var args []string
		for _, e := range call.Args {
			args = append(args, v.quotedTerm(e))
		}
		failure := app(v.calls[call.ID].ns+".interpreted", args)
		result := failureTerm(n.Values, v.quotedTerm)
		if v.p.genericLoop() {
			result = par(".panic " + v.quotedTerm(n.Values[0]) + " " + v.quotedTerm(n.Values[1]))
		}
		return par("let failed := " + failure + "; " + result)
	}
	if n.Kind == "panic" {
		if v.p.HasMemoryPair() && v.p.genericLoop() {
			return par(".panic " + v.quotedTerm(n.Values[0]) + " " + v.quotedTerm(n.Values[1]))
		}
		if v.acyclicCalls != nil {
			return "none"
		}
		if v.encoding != stepResult && v.encoding != panicResult {
			v.reject("panic outcome unavailable")
		}
		if v.p.FailureState && v.encoding == panicResult {
			return failureTerm(n.Values, v.quotedTerm)
		}
		return ".panic"
	}
	values := make([]string, len(n.Values))
	for i, e := range n.Values {
		values[i] = v.quotedTerm(e)
	}
	if n.Kind == "next" {
		for len(values) < len(v.slots) {
			values = append(values, "0")
		}
		return fmt.Sprintf("(.next %s)", strings.Join(values, " "))
	}
	switch v.encoding {
	case scalarResult:
		constructor := "number"
		if n.Values[0].Type == "bool" {
			constructor = "flag"
		}
		return fmt.Sprintf("(.%s %s)", constructor, values[0])
	case optionalResult:
		if v.p.Step == nil {
			if len(values) == 1 {
				return fmt.Sprintf("(some %s)", values[0])
			}
			return fmt.Sprintf("(some (%s))", strings.Join(values, ", "))
		}
	case stepResult:
		if v.p.genericLoop() {
			return par(app(".done", values))
		}
		values[0] = v.quoteIntResult(n.Values[0], values[0])
	case panicResult:
		return "(.done " + tuple(values) + ")"
	default:
		if len(values) == 1 {
			return values[0]
		}
		return fmt.Sprintf("(%s)", strings.Join(values, ", "))
	}
	return fmt.Sprintf("(.done %s)", strings.Join(values, " "))
}

func (v *view) quoteIntResult(e *Expr, value string) string {
	if e.Type == "bool" {
		if e.Op != "const" {
			return fmt.Sprintf("(if %s then 1 else 0)", v.quoteTest(e))
		}
		if e.Value == "true" {
			return "1"
		}
		return "0"
	}
	if !v.signed && e.Op != "const" {
		return fmt.Sprintf("(Int.ofNat %s)", value)
	}
	return value
}

type quotedChecks struct {
	guards         []string
	divisionFaults []string
	call           *Expr
}

func (v *view) quoteChecks(es []*Expr, wrapped map[string]bool) quotedChecks {
	var checks quotedChecks
	var increments []string
	for _, e := range es {
		var guard string
		switch e.Op {
		case "call":
			if v.calls[e.ID].encoding != directResult {
				if checks.call != nil {
					v.reject("multiple partial calls in one block")
				}
				checks.call = e
			}
		case "read", "store":
			x, i := v.quotedTerm(e.Args[0]), v.quotedTerm(e.Args[1])
			if v.signed {
				guard = fmt.Sprintf("0 ≤ %[1]s ∧ %[1]s < (%[2]s.length : Int)", i, x)
			} else {
				guard = fmt.Sprintf("%s < %s.length", i, x)
			}
		case "<<", ">>":
			if _, ok := smallBound(v.p, e.Args[1]); !ok && signedShiftCheck(e) {
				guard = "0 ≤ " + v.quotedTerm(e.Args[1])
			}
		case "+":
			if v.wrapInt() {
				continue
			}
			if v.mixed {
				if _, ok := smallBound(v.p, e); !ok {
					guard = fmt.Sprintf("-indexLimit ≤ %[1]s ∧ %[1]s < indexLimit", v.quotedTerm(e))
				}
				break
			}
			if v.machine {
				continue
			}
			if wrapped[checkKey(e)] {
				continue
			}
			rhs := e.Args[1]
			guard = v.quotedTerm(e) + " < indexLimit"
			if v.signed && (rhs.Op != "const" || strings.HasPrefix(rhs.Value, "-")) {
				guard = fmt.Sprintf("-indexLimit ≤ %s ∧ %s", v.quotedTerm(e), guard)
			}
			if v.encoding == stepResult && !v.signed {
				increments = append(increments, guard)
				continue
			}
		case "*":
			if v.machine || v.wrapInt() {
				continue
			}
			// Only a checked index projection requires a product bound.
			if !v.signed {
				v.reject("unsupported int multiplication")
			}
			guard = fmt.Sprintf("-indexLimit ≤ %[1]s ∧ %[1]s < indexLimit", v.quotedTerm(e))
		case "-":
			if v.machine || v.wrapInt() {
				continue
			}
			x, y := e.Args[0], e.Args[1]
			if !v.signed {
				guard = fmt.Sprintf("%s ≤ %s", v.quotedTerm(y), v.quotedTerm(x))
			} else if y.Op != "const" || y.Value != "1" {
				guard = fmt.Sprintf("-indexLimit ≤ %[1]s ∧ %[1]s < indexLimit", v.quotedTerm(e))
			} else if x.Op != "len" {
				guard = "-indexLimit ≤ " + v.quotedTerm(e)
			}
		case "/", "%":
			denominator := e.Args[1]
			if denominator.Op == "const" && denominator.Value != "0" {
				continue
			}
			value := v.quotedTerm(denominator)
			switch v.encoding {
			case directResult:
				v.reject("potential division by zero in a total value function")
			case scalarResult:
				checks.divisionFaults = append(checks.divisionFaults, value+" = 0")
			default:
				guard = value + " ≠ 0"
			}
		default:
			v.reject("unsupported deferred operation " + e.Op)
		}
		if guard != "" {
			checks.guards = append(checks.guards, guard)
		}
	}
	// The scan certificate groups index overflow checks before bounds checks.
	slices.Reverse(increments)
	checks.guards = append(increments, checks.guards...)
	return checks
}

func (v *view) quoteCall(e *Expr, code string) string {
	abi := v.callABI(e)
	args := make([]string, 0, len(e.Args)+1)
	for i, arg := range e.Args {
		args = append(args, v.quotedTerm(arg))
		if i == 0 && abi.padding {
			args = append(args, "[]")
		}
	}
	fn := abi.ns + ".interpreted"
	if e.ID == selfCallee {
		fn = "recur"
	}
	call := app(fn, args)
	if name := v.orderedCalls[e.Site]; name != "" {
		invalid := ".invalid"
		if v.p.Step == nil {
			invalid = "none"
		}
		return quoteBindPartial(abi.encoding, call, invalid, name, code)
	}
	if abi.encoding == optionalResult {
		return fmt.Sprintf("(match %s with | none => %s | some bound => %s)", call, quoteYield(".invalid"), code)
	}
	return fmt.Sprintf("(match %s with | .done bound => %s | .panic => %s | .exhausted => %s | _ => %s)",
		call, code, quoteYield(".panic"), quoteYield(".exhausted"), quoteYield(".invalid"))
}

// A word shift consumes a wrapping sum rather than a checked index sum.
// Find these operands from the IR independently of executable lowering.
func quotedWordSums(roots ...*Node) map[string]bool {
	wrapped := make(map[string]bool)
	seen := make(map[*Expr]bool)
	var visitExpr func(*Expr)
	visitExpr = func(e *Expr) {
		if e == nil || seen[e] {
			return
		}
		seen[e] = true
		if sum, _, ok := wordSum(e); ok {
			wrapped[checkKey(sum)] = true
		}
		for _, arg := range e.Args {
			visitExpr(arg)
		}
	}
	var visitNode func(*Node)
	visitNode = func(n *Node) {
		if n == nil {
			return
		}
		for _, e := range n.Checks {
			visitExpr(e)
		}
		for _, e := range n.Values {
			visitExpr(e)
		}
		visitExpr(n.Cond)
		visitNode(n.Yes)
		visitNode(n.No)
	}
	for _, n := range roots {
		visitNode(n)
	}
	return wrapped
}

// quoteFinish projects terminal states for the interpreter independently
// of the executable run function.
func (v *view) quoteFinish() string {
	if v.encoding == stepResult {
		return "| other => .inr other"
	}
	if len(v.p.Results) > 2 {
		fields := numbered("field", len(v.p.Results))
		return fmt.Sprintf("| .done %s => .inr (some (%s))\n  | _ => .inr none",
			strings.Join(fields, " "), strings.Join(fields, ", "))
	}
	if len(v.p.Results) == 2 {
		return "| .done r found => .inr (some (r, found))\n  | _ => .inr none"
	}
	return "| .done r => .inr (some r)\n  | _ => .inr none"
}
