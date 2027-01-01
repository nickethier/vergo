package core

import (
	"fmt"
	"maps"
	"slices"
)

// An explicit-fuel edge always borrows the caller's remaining visits.
// Legacy value-IR loops retain separate, input-dependent budgets. Validate
// accepts a shared edge only at the root with a unique continuation.
func (p *Program) sharedCallee() *Program {
	if !p.OwnFuel && len(p.Callees) == 1 && p.Callees[0].genericLoop() && !p.Callees[0].OwnFuel {
		return p.Callees[0]
	}
	return nil
}

// RenderedCallees are the separate definitions on the checked Lean
// boundary. An inlined frame retains its own ordinary calls.
func (p *Program) RenderedCallees() []*Program {
	if p.Shortened() {
		return nil
	}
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
	args    []*Expr
	offset  int
	sites   int // added to the sites of a callee, so that they differ from its caller's
	result  *Expr
	results []*Expr // of a call with several results, which its caller extracts
}

func (f loopFrame) expr(e *Expr) *Expr {
	if e == nil {
		return nil
	}
	x := *e
	if e.needsSite() {
		x.Site += f.sites
	}
	switch e.Op {
	case "call":
		if f.result != nil {
			return f.result
		}
	case "extract":
		if f.results != nil && isFrameCall(e.Args[0]) {
			return f.results[e.ID]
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

// callContinuation splits an acyclic caller at its loop call. before runs on the
// way to the call and rest runs once it returns. The checks in seen come before
// the call on that path.
type callContinuation struct {
	edge   **Node
	call   *Expr
	before []*Expr
	rest   *Node
	seen   []*Expr
}

// splitEntry copies the caller's entry and finds its only call.
func (p *Program) splitEntry(entry **Node) (callContinuation, bool) {
	var c callContinuation
	sites := 0
	var scan func(**Node, []*Expr)
	scan = func(edge **Node, seen []*Expr) {
		n := *edge
		for i, e := range n.Checks {
			if isFrameCall(e) {
				if sites++; sites == 1 {
					rest := *n
					rest.Checks = n.Checks[i+1:]
					c = callContinuation{edge, e, n.Checks[:i], &rest, slices.Concat(seen, n.Checks[:i])}
				}
			}
		}
		if n.Kind == "branch" {
			seen = slices.Concat(seen, n.Checks)
			scan(&n.Yes, seen)
			scan(&n.No, seen)
		}
	}
	scan(entry, nil)
	return c, sites == 1 && usesResult(c.rest, c.call)
}

// The caller has to use the result, and only the result of this call.
func usesResult(n *Node, call *Expr) bool {
	used, only := false, true
	walkNode(n, func(e *Expr) {
		if e.Op == "call" {
			used = true
			only = only && checkKey(e) == checkKey(call)
		}
	})
	return used && only
}

// walkNode visits every expression below n, with its operands first.
func walkNode(n *Node, visit func(*Expr)) {
	var expr func(*Expr)
	expr = func(e *Expr) {
		for _, a := range e.Args {
			expr(a)
		}
		visit(e)
	}
	for ; n != nil; n = n.No {
		for _, e := range slices.Concat(n.Checks, n.Values) {
			expr(e)
		}
		if n.Cond != nil {
			expr(n.Cond)
		}
		walkNode(n.Yes, visit)
	}
}

// resume continues the caller wherever the callee returns.
func (c callContinuation) resume(p *Program, bodies ...**Node) error {
	size := 1
	walkNode(c.rest, func(*Expr) { size++ })
	var work expansionWork
	var scan func(**Node) error
	scan = func(edge **Node) error {
		n := *edge
		switch n.Kind {
		case "branch":
			if err := scan(&n.Yes); err != nil {
				return err
			}
			return scan(&n.No)
		case "return":
			if !work.charge(size, maxIRSize) {
				return refusal{fmt.Errorf("%s: excessive loop call expansion", p.Function), errLimit}
			}
			frame := loopFrame{result: n.Values[0]}
			if len(n.Values) != 1 {
				frame = loopFrame{results: n.Values}
			}
			rest := frame.body(c.rest)
			rest.Checks = slices.Concat(n.Checks, rest.Checks)
			*edge = rest
		}
		return nil
	}
	for _, b := range bodies {
		if err := scan(b); err != nil {
			return err
		}
	}
	return nil
}

// recheck repeats the checks before the call that a pass relies on, such as
// the bounds of an element passed as an argument. A check holds for one pass
// only, but these are about inputs, which cannot change, so they never fail.
func (c callContinuation) recheck(step *Node) []*Expr {
	needed := make(map[string]bool)
	mark := func(e *Expr) {
		if requiresCheck(e) && !isFrameCall(e) {
			needed[checkKey(e)] = true
		}
	}
	walkNode(step, mark)
	var again []*Expr
	for _, e := range slices.Backward(c.seen) {
		if needed[checkKey(e)] {
			again = append(again, e)
			walkNode(&Node{Checks: []*Expr{e}}, mark)
		}
	}
	slices.Reverse(again)
	return again
}

// Project a validated call into the existing Lean driver. Execution uses
// the original frames, so failure sites and the caller chain survive.
// No synthetic transition may charge a visit on entry or return.
func (p *Program) projectLoopCall(q *Program) (*Program, error) {
	out := *p
	out.Callees = q.Callees
	out.Erased |= q.Erased
	out.Variables = slices.Compact(slices.Sorted(slices.Values(slices.Concat(out.Variables, q.Variables))))
	if p.Step == nil {
		entry := loopFrame{}.body(p.Entry)
		site, ok := p.splitEntry(&entry)
		if !ok || len(q.Results) != 1 && (len(q.Results) == 0 || !q.localStructs()) {
			return nil, fmt.Errorf("%s: expected one loop call whose result is used", p.Function)
		}
		inner := loopFrame{args: site.call.Args, sites: maxIRSize}
		start, step := inner.body(q.Entry), inner.body(q.Step)
		// Returning through the caller adds no visit and cannot intercept
		// failure or exhaustion.
		if err := site.resume(p, &start, &step); err != nil {
			return nil, err
		}
		start.Checks = slices.Concat(site.before, start.Checks)
		step.Checks = slices.Concat(site.recheck(step), step.Checks)
		*site.edge = start
		out.Version, out.Slots, out.StructSlots = q.Version, q.Slots, q.StructSlots
		if p.localStructs() {
			out.Version = wireVersion(explicitFuel | branchStores)
		}
		out.joined = true
		if len(q.Records) != 0 {
			out.Records = maps.Clone(q.Records)
			maps.Copy(out.Records, p.Records) // Validate found the same schemas.
		}
		out.Entry, out.Step = entry, step
		out.renumberSites()
		return &out, nil
	}
	// A suspended caller can be read while the callee runs. Only
	// pure arguments may be recomputed from its frozen slots.
	if !scalarTypes(q.Inputs) || len(q.Results) != 1 || q.Entry.Kind != "next" || p.localStructs() || q.localStructs() {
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
	inner := loopFrame{args: site.call.Args, offset: len(p.Slots), sites: maxIRSize}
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
	out.renumberSites()
	return &out, nil
}

// renumberSites restores source order after a projection. A site can occur on
// several paths, which then get different numbers. The nodes must be p's own,
// but they can share expressions.
func (p *Program) renumberSites() {
	next := 0
	var walk func(*Node, map[int]int)
	walk = func(n *Node, sites map[int]int) {
		if n == nil {
			return
		}
		sites = maps.Clone(sites)
		var rename func(*Expr) *Expr
		rename = func(e *Expr) *Expr {
			x := *e
			if x.needsSite() {
				x.Site = sites[x.Site]
			}
			x.Args = make([]*Expr, len(e.Args))
			for i, a := range e.Args {
				x.Args[i] = rename(a)
			}
			return &x
		}
		for i, e := range n.Checks {
			if e.needsSite() {
				sites[e.Site] = next
				next++
			}
			n.Checks[i] = rename(e)
		}
		for i, e := range n.Values {
			n.Values[i] = rename(e)
		}
		if n.Cond != nil {
			n.Cond = rename(n.Cond)
		}
		walk(n.Yes, sites)
		walk(n.No, sites)
	}
	walk(p.Entry, map[int]int{})
	walk(p.Step, map[int]int{})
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
				return refusal{fmt.Errorf("%s: excessive loop call expansion", p.Function), errLimit}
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
