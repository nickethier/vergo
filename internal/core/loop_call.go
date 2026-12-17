package core

import (
	"fmt"
	"slices"
)

// fuseLoopCall turns a statically known continuation into one additional
// phase of the caller's typed loop. A transition always ends at the next
// Go header or the caller's return, never at a synthetic call/return site.
// One static site and one helper exit keep the continuation unique.
func (l *lowering) fuseLoopCall() error {
	p := l.p
	if !p.genericLoop() || len(p.Callees) != 1 || !p.Callees[0].genericLoop() {
		return nil
	}
	q := p.Callees[0]
	if q.Package != p.Package || len(q.TypeArgs) != 0 || len(q.Callees) != 0 || len(q.Results) != 1 ||
		!scalarTypes(q.Inputs) || q.Entry.Kind != "next" {
		return fmt.Errorf("%s: expected a local scalar loop with unconditional entry", p.Function)
	}
	if err := Validate(q); err != nil {
		return err
	}
	effects := summarizeEffects(q)
	if effects.MayPanic || effects.ReadsMemory || effects.WritesMemory || effects.Allocates {
		return fmt.Errorf("%s: expected a non-panicking scalar loop helper", p.Function)
	}

	site, exit := loopCallEdges(p, q)
	if site == nil {
		return fmt.Errorf("%s: expected one loop call in step, one helper exit and no other checks", p.Function)
	}
	continuation := *site
	call := continuation.Checks[0]
	if !slices.EqualFunc(call.Args, q.Inputs, func(e *Expr, t string) bool { return e != nil && e.Type == t }) || call.Type != q.Results[0] {
		return fmt.Errorf("%s: incompatible loop call arguments or result", p.Function)
	}

	bindLoopArguments(q, len(p.Slots), call.Args)
	if err := l.extendLoopFrames(q); err != nil {
		return err
	}

	// All uses in the continuation share the original SSA call expression.
	// The helper's exit runs that continuation in the same visit.
	continuation.Checks = nil
	result := (*exit).Values[0]
	*call = *result
	*exit = continuation
	*site = q.Entry
	p.Slots = append(p.Slots, q.Slots...)
	p.Step = &Node{Kind: "branch", Cond: &Expr{Op: "slot", ID: len(p.Slots), Type: "bool"}, Yes: q.Step, No: p.Step}
	p.Slots = append(p.Slots, "bool")
	p.Erased |= q.Erased
	p.Callees = nil
	return nil
}

// Keep pointers to edges so moving the continuation preserves the source
// locations keyed by its original nodes.
func loopCallEdges(p, q *Program) (site, exit **Node) {
	// The argument expressions can be shared because they only read the
	// frozen outer frame. No ordered operations may be moved past this call.
	var scan func(**Node, bool) bool
	scan = func(edge **Node, inner bool) bool {
		n := *edge
		if len(n.Checks) > 0 {
			if inner || site != nil || len(n.Checks) != 1 || n.Checks[0].Op != "call" {
				return false
			}
			site = edge
		}
		if n.Kind == "branch" {
			return scan(&n.Yes, inner) && scan(&n.No, inner)
		}
		if inner && n.Kind == "return" {
			if exit != nil {
				return false
			}
			exit = edge
		}
		return true
	}
	if !scan(&p.Entry, false) || site != nil || len(q.Entry.Checks) != 0 ||
		!scan(&p.Step, false) || site == nil || !scan(&q.Step, true) || exit == nil {
		return nil, nil
	}
	return site, exit
}

func bindLoopArguments(q *Program, offset int, actuals []*Expr) {
	// Lowering owns a fresh helper tree. Rebase its slots before substituting
	// arguments, so slots in the caller's actuals keep their original indices.
	var args []*Expr
	visitExpressions(q, func(e *Expr) bool {
		switch e.Op {
		case "slot":
			e.ID += offset
		case "arg":
			args = append(args, e)
		}
		return false
	})
	for _, e := range args {
		*e = *actuals[e.ID]
	}
}

func (l *lowering) extendLoopFrames(q *Program) error {
	p := l.p
	// Outer transitions clear the inactive frame. Inner transitions preserve
	// every caller slot and update only helper slots. All writes are parallel.
	var frozen, idle []*Expr
	for i, t := range p.Slots {
		frozen = append(frozen, &Expr{Op: "slot", ID: i, Type: t})
	}
	for _, t := range q.Slots {
		idle = append(idle, l.zeroField(t, nil))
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
			if !l.work.charge(len(p.Slots)+len(q.Slots)+1, maxIRSize) {
				return fmt.Errorf("%s: excessive loop call expansion", p.Function)
			}
			if inner {
				p.locations.exits[n] = q.locations.exits[n]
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
