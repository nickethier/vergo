package core

import (
	"fmt"
	"slices"
)

// An explicit-fuel edge always borrows the caller's remaining visits.
// Legacy value-IR loops retain separate, input-dependent budgets. Validate
// accepts a shared edge only at the root with a unique continuation.
func (p *Program) sharedCallee() *Program {
	if len(p.Callees) == 1 && p.Callees[0].genericLoop() {
		return p.Callees[0]
	}
	return nil
}

// RenderedCallees are the separate definitions on the checked Lean
// boundary. An inlined frame retains its own ordinary calls.
func (p *Program) RenderedCallees() []*Program {
	if q := p.sharedCallee(); q != nil {
		return q.Callees
	}
	return p.Callees
}

// A frame binds a callee's arguments (including its closure environment)
// and slots, or binds the unique call result in its caller's continuation.
// Copy even shared nodes: the validated source IR and JSON-restored trees
// must project identically, independently of Go pointer identity.
type loopFrame struct {
	args   []*Expr
	offset int
	result *Expr
}

func (f loopFrame) expr(e *Expr) *Expr {
	if e == nil {
		return nil
	}
	x := *e
	switch e.Op {
	case "call":
		if f.result != nil {
			return f.result
		}
	case "slot":
		x.ID += f.offset
	case "arg":
		if f.args != nil {
			return f.args[e.ID]
		}
	}
	x.Args = f.values(e.Args)
	return &x
}

func (f loopFrame) values(es []*Expr) []*Expr {
	out := make([]*Expr, len(es))
	for i, e := range es {
		out[i] = f.expr(e)
	}
	return out
}

func (f loopFrame) body(n *Node) *Node {
	if n == nil {
		return nil
	}
	m := *n
	m.Checks = f.values(n.Checks)
	m.Values = f.values(n.Values)
	m.Cond = f.expr(n.Cond)
	m.Yes, m.No = f.body(n.Yes), f.body(n.No)
	return &m
}

// A wrapper can transform its one checked call result with pure operations.
// Reject discarded calls and expressions that need another ordered check.
func usesFrameResult(e, call *Expr) bool {
	if e.Op == "call" {
		return checkKey(e) == checkKey(call)
	}
	if requiresCheck(e) {
		return false
	}
	return slices.ContainsFunc(e.Args, func(a *Expr) bool { return usesFrameResult(a, call) })
}

// Project a validated call into the existing Lean driver. Execution uses
// the original frames, so failure sites and the caller chain survive.
// No synthetic transition may charge a visit on entry or return.
func (p *Program) projectLoopCall(q *Program) (*Program, error) {
	out := *p
	out.Callees = q.Callees
	out.Erased |= q.Erased
	if p.Step == nil {
		n := p.Entry
		at := len(n.Checks) - 1
		if n.Kind != "return" || at < 0 || n.Checks[at].Op != "call" || len(n.Values) != 1 ||
			len(q.Results) != 1 || !usesFrameResult(n.Values[0], n.Checks[at]) || slices.ContainsFunc(n.Checks[:at], isFrameCall) {
			return nil, fmt.Errorf("%s: expected a single forwarded call result", p.Function)
		}
		entry := loopFrame{args: n.Checks[at].Args}
		out.Version, out.Slots = q.Version, q.Slots
		out.Entry, out.Step = entry.body(q.Entry), entry.body(q.Step)
		// Bind the result only on normal exit. Returning through a pure
		// expression adds no visit and cannot intercept failure or exhaustion.
		if n.Values[0].Op != "call" {
			exit := loopExit(&out.Step)
			if out.Entry.Kind != "next" || exit == nil {
				return nil, fmt.Errorf("%s: expected one loop exit for result continuation", p.Function)
			}
			resume := loopFrame{result: (*exit).Values[0]}
			(*exit).Values = resume.values(n.Values)
		}
		out.Entry.Checks = slices.Concat(n.Checks[:at], out.Entry.Checks)
		return &out, nil
	}
	// A suspended caller can be read while the callee runs. Only
	// pure arguments may be recomputed from its frozen slots.
	if !scalarTypes(q.Inputs) || len(q.Results) != 1 || q.Entry.Kind != "next" {
		return nil, fmt.Errorf("%s: unsupported loop call boundary", p.Function)
	}
	// A unique call check means every validated use in the continuation
	// has that site's identity and arguments (including after JSON replay).
	caller := loopFrame{result: new(Expr)}
	out.Entry, out.Step = caller.body(p.Entry), caller.body(p.Step)
	site, err := loopCallSite(p, &out)
	if err != nil {
		return nil, err
	}
	inner := loopFrame{args: site.call.Args, offset: len(p.Slots)}
	child := *q
	child.Entry, child.Step = inner.body(q.Entry), inner.body(q.Step)
	if err := extendLoopFrames(&out, &child); err != nil {
		return nil, err
	}
	exit := loopExit(&child.Step)
	if exit == nil {
		return nil, fmt.Errorf("%s: expected one helper exit", p.Function)
	}
	*caller.result = *(*exit).Values[0]
	// Checks in the final header occur before the continuation, even
	// for a discarded result. A panic bypasses the continuation.
	continuation := *site.edge
	child.Entry.Checks = slices.Concat(continuation.Checks[:site.index], child.Entry.Checks)
	continuation.Checks = slices.Concat((*exit).Checks, continuation.Checks[site.index+1:])
	*exit = continuation
	*site.edge = child.Entry
	out.Slots = slices.Concat(p.Slots, q.Slots, []string{"bool"})
	out.Step = &Node{Kind: "branch", Cond: &Expr{Op: "slot", ID: len(out.Slots) - 1, Type: "bool"}, Yes: child.Step, No: out.Step}
	return &out, nil
}

type continuationSite struct {
	edge  **Node
	index int
	call  *Expr
}

func isFrameCall(e *Expr) bool { return e.Op == "call" }

// Split the caller's ordered checks exactly at the invocation. The
// projected graph must pass dominance again, including uses of values
// defined before suspension. No checked expression may move unchecked
// into another visit.
func loopCallSite(p, out *Program) (continuationSite, error) {
	var site continuationSite
	var scan func(*Node, **Node) bool
	scan = func(n *Node, edge **Node) bool {
		for i, e := range n.Checks {
			if isFrameCall(e) {
				if site.edge != nil {
					return false
				}
				site = continuationSite{edge, i, e}
			}
		}
		return n.Kind != "branch" || scan(n.Yes, &(*edge).Yes) && scan(n.No, &(*edge).No)
	}
	if !scan(p.Entry, &out.Entry) || site.edge != nil || !scan(p.Step, &out.Step) || site.edge == nil {
		return site, fmt.Errorf("%s: expected one loop call in step", p.Function)
	}
	return site, nil
}

func loopExit(step **Node) (exit **Node) {
	var scan func(**Node) bool
	scan = func(edge **Node) bool {
		n := *edge
		switch n.Kind {
		case "branch":
			return scan(&n.Yes) && scan(&n.No)
		case "return":
			if exit != nil {
				return false
			}
			exit = edge
		}
		return true
	}
	if !scan(step) {
		return nil
	}
	return exit
}

func extendLoopFrames(p, q *Program) error {
	var work expansionWork
	// Outer transitions clear the inactive frame. Inner transitions preserve
	// every caller slot and update only helper slots. All writes are parallel.
	var frozen, idle []*Expr
	for i, t := range p.Slots {
		frozen = append(frozen, &Expr{Op: "slot", ID: i, Type: t})
	}
	for _, t := range q.Slots {
		idle = append(idle, zeroLiteral(t))
	}
	var extend func(*Node, bool) error
	extend = func(n *Node, inner bool) error {
		switch n.Kind {
		case "branch":
			if err := extend(n.Yes, inner); err != nil {
				return err
			}
			return extend(n.No, inner)
		case "next":
			if !work.charge(len(p.Slots)+len(q.Slots)+1, maxIRSize) {
				return fmt.Errorf("%s: excessive loop call expansion", p.Function)
			}
			if inner {
				n.Values = slices.Concat(frozen, n.Values)
			} else {
				n.Values = append(n.Values, idle...)
			}
			n.Values = append(n.Values, boolLiteral(inner))
		}
		return nil
	}
	for _, unit := range []*Program{p, q} {
		for _, n := range []*Node{unit.Entry, unit.Step} {
			if err := extend(n, unit == q); err != nil {
				return err
			}
		}
	}
	return nil
}
