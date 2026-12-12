package core

import (
	"fmt"
	"maps"
)

func (v *view) numberCalls(n *Node) {
	if n == nil {
		return
	}
	for _, e := range n.Checks {
		if e.Op == "call" && v.acyclicCalls[e] == "" {
			v.acyclicCalls[e] = fmt.Sprintf("bound%d", len(v.acyclicCalls))
		}
	}
	v.numberCalls(n.Yes)
	v.numberCalls(n.No)
}

// A quoted read or division uses a total Lean primitive. Require a check
// on every path to its use. SSA values are shared by pointer by Load.
// A check on the other branch or a previous iteration cannot justify a use.
func (v *view) effects(n *Node, seen map[*Expr]bool) {
	if n == nil {
		return
	}
	var visit func(*Expr)
	visit = func(e *Expr) {
		if e == nil {
			return
		}
		switch e.Op {
		case "read", "store", "call", "/", "%":
			if !seen[e] {
				v.reject("missing dominating check for " + e.Op)
			}
		case "<<", ">>":
			if v.mixed && e.Args[1].Type == "int" {
				if _, ok := smallBound(v.p, e.Args[1]); !ok {
					v.reject("unbounded signed shift count")
				}
			}
		case "+", "-", "*":
			if e.Type == "int" && !seen[e] {
				v.reject("missing integer check")
			}
			if e == v.wrapped {
				v.reject("wrapped sum also used as a signed value")
			}
		case "convert":
			if sum, _, ok := wordSum(e); ok {
				if !seen[sum] {
					v.reject("missing machine sum check")
				}
				for _, x := range sum.Args {
					visit(x)
				}
				return
			}
		}
		for _, x := range e.Args {
			visit(x)
		}
	}
	// A partial result is bound by the renderer for the rest of this path.
	// Reject a second writable binding that could shadow still-live memory.
	bound := false
	for e := range seen {
		if e.Op == "call" && v.p.Callees[e.ID].Writable {
			bound = true
			break
		}
	}
	for _, e := range n.Checks {
		for _, x := range e.Args {
			visit(x)
		}
		if v.acyclicCalls == nil && e.Op == "call" && v.calls[e.ID].encoding != directResult {
			if v.p.Callees[e.ID].Writable {
				if bound {
					v.reject("multiple writable calls on one path between loop transitions")
				}
				bound = true
			} else {
				if v.partial != nil && v.partial != e {
					v.reject("multiple partial call sites")
				}
				v.partial = e
			}
		}
		seen[e] = true
	}
	visit(n.Cond)
	for _, e := range n.Values {
		visit(e)
	}
	if n.Kind == "branch" {
		v.effects(n.Yes, maps.Clone(seen))
		v.effects(n.No, seen)
	}
}
