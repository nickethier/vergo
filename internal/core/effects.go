package core

import (
	"encoding/json"
	"fmt"
)

func (v *view) numberCalls(n *Node) {
	if n == nil {
		return
	}
	for _, e := range n.Checks {
		if e.Op != "call" {
			continue
		}
		if v.acyclicCalls != nil && v.acyclicCalls[e.Site] == "" {
			v.acyclicCalls[e.Site] = fmt.Sprintf("bound%d", len(v.acyclicCalls))
		}
		if v.orderedCalls != nil && v.callABI(e).encoding != directResult && v.orderedCalls[e.Site] == "" {
			v.orderedCalls[e.Site] = fmt.Sprintf("b%d", len(v.orderedCalls))
		}
	}
	v.numberCalls(n.Yes)
	v.numberCalls(n.No)
}

// Assign identity only to operations whose occurrences must remain distinct.
// Walk the finished tree in source order so identity survives JSON and does
// not depend on allocation order or source positions.
func (e *Expr) needsSite() bool {
	return e.Op == "call" || e.Op == "make" || e.Op == "store" && isSlice(e.Type)
}

func (p *Program) numberSites() {
	next := 0
	var walk func(*Node)
	walk = func(n *Node) {
		if n == nil {
			return
		}
		for _, e := range n.Checks {
			if e.needsSite() {
				e.Site = next
				next++
			}
		}
		walk(n.Yes)
		walk(n.No)
	}
	walk(p.Entry)
	walk(p.Step)
}

// Dominance is established by Validate. Only restrictions of the chosen
// Lean representation remain here.
func (v *view) effects(n *Node) {
	if n == nil {
		return
	}
	var visit func(*Expr)
	visit = func(e *Expr) {
		if e == nil || v.wrapped == nil {
			return
		}
		if sum, _, ok := wordSum(e); ok {
			for _, x := range sum.Args {
				visit(x)
			}
			return
		}
		if e.Op == "+" && checkKey(e) == checkKey(v.wrapped) {
			v.reject("wrapped sum also used as a signed value")
		}
		for _, x := range e.Args {
			visit(x)
		}
	}
	for _, e := range n.Checks {
		for _, x := range e.Args {
			visit(x)
		}
		if !v.p.OwnFuel && v.acyclicCalls == nil && v.orderedCalls == nil && e.Op == "call" && v.callABI(e).encoding != directResult && v.callABI(e).encoding != panicResult {
			if v.partial != nil && v.partial.Site != e.Site {
				v.reject("multiple partial call sites")
			}
			v.partial = e
		}
	}
	visit(n.Cond)
	for _, e := range n.Values {
		visit(e)
	}
	if n.Kind == "branch" {
		v.effects(n.Yes)
		v.effects(n.No)
	}
}

// Keys include the complete operand tree, including the site of every
// call and mutable store. A site never authorizes changed operands.
type checkedExpressions map[string]int

func checkKey(e *Expr) string {
	data, _ := json.Marshal(e) // Validated, bounded expressions contain only JSON primitives.
	return string(data)
}

// Record a check now and return the action to undo it on leaving this path.
func (c checkedExpressions) record(e *Expr) func() {
	key := checkKey(e)
	c[key]++
	return func() { c[key]-- }
}

func requiresCheck(e *Expr) bool {
	return operationCheck(e) != noCheck
}

func (c checkedExpressions) available(e *Expr) bool {
	return c.ready(e, requiresCheck)
}

func (c checkedExpressions) ready(e *Expr, partial func(*Expr) bool) bool {
	if partial(e) {
		return c[checkKey(e)] > 0
	}
	for _, a := range e.Args {
		if !c.ready(a, partial) {
			return false
		}
	}
	return true
}

// A check becomes available only after all its operands and expires at
// block exit. Entry and loop step start with independent scopes.
func (c checkedExpressions) path(n *Node, partial func(*Expr) bool) error {
	for i, e := range n.Checks {
		if len(n.OnFailure) > 0 {
			for _, v := range n.OnFailure[i] {
				if !c.ready(v, partial) {
					return fmt.Errorf("unchecked failure snapshot")
				}
			}
		}
		if !partial(e) {
			return fmt.Errorf("unsupported check %s", e.Op)
		}
		for _, a := range e.Args {
			if !c.ready(a, partial) {
				return fmt.Errorf("unchecked operand of %s", e.Op)
			}
		}
		defer c.record(e)()
	}
	if n.Kind == "branch" {
		if !c.ready(n.Cond, partial) {
			return fmt.Errorf("unchecked condition")
		}
		if err := c.path(n.Yes, partial); err != nil {
			return err
		}
		return c.path(n.No, partial)
	}
	for _, e := range n.Values {
		if !c.ready(e, partial) {
			return fmt.Errorf("unchecked %s operand", n.Kind)
		}
	}
	return nil
}
