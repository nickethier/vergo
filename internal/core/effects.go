package core

import (
	"encoding/json"
	"fmt"
	"maps"
)

func (v *view) numberCalls(n *Node) {
	if n == nil {
		return
	}
	for _, e := range n.Checks {
		if e.Op != "call" {
			continue
		}
		if v.acyclicCalls != nil && v.acyclicCalls[e] == "" {
			v.acyclicCalls[e] = fmt.Sprintf("bound%d", len(v.acyclicCalls))
		}
		if v.orderedCalls != nil && v.callABI(e).encoding != directResult && v.orderedCalls[e] == "" {
			v.orderedCalls[e] = fmt.Sprintf("b%d", len(v.orderedCalls))
		}
	}
	v.numberCalls(n.Yes)
	v.numberCalls(n.No)
}

// A quoted read or division uses a total Lean primitive. Require a check
// on every path to its use. SSA values are shared by pointer by Load.
// A check on the other branch or a previous iteration cannot justify a use.
func (v *view) effects(n *Node, seen map[*Expr]bool) {
	// Receiver replay, generic loops and pure collection paths establish
	// dominance structurally, including after a JSON round trip.
	if n == nil || v.p.WritableReceiver || v.p.genericLoop() || v.p.structuralCollectionChecks() {
		return
	}
	var visit func(*Expr)
	visit = func(e *Expr) {
		if e == nil {
			return
		}
		switch e.Op {
		case "substring", "read", "store", "call", "/", "%":
			if !seen[e] {
				v.reject("missing dominating check for " + e.Op)
			}
		case "<<", ">>":
			if signedShiftCheck(e) && !seen[e] {
				v.reject("missing dominating check for signed shift")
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
	for _, e := range n.Checks {
		for _, x := range e.Args {
			visit(x)
		}
		if v.acyclicCalls == nil && v.orderedCalls == nil && e.Op == "call" && v.callABI(e).encoding != directResult && v.callABI(e).encoding != panicResult {
			if v.partial != nil && v.partial != e {
				v.reject("multiple partial call sites")
			}
			v.partial = e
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

// For immutable expressions, a dominating check of the same operands
// establishes safety even when decoding JSON erased shared SSA pointers.
// Calls and mutable memory require stronger identity and never use this path.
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

// An array update constructs a fresh value. Unlike slice writes, it has
// no external effect, so a structurally identical checked update suffices.
func immutableCheck(e *Expr) bool {
	return checkedArithmetic(e) || signedShiftCheck(e) || e.Op == "substring" || e.Op == "read" || e.Op == "store" && isArray(e.Type)
}

func (c checkedExpressions) available(e *Expr) bool {
	if immutableCheck(e) {
		return c[checkKey(e)] > 0
	}
	if e.Op == "call" || e.Op == "store" {
		return false
	}
	for _, a := range e.Args {
		if !c.available(a) {
			return false
		}
	}
	return true
}

func (c checkedExpressions) path(n *Node) error {
	for _, e := range n.Checks {
		if !immutableCheck(e) {
			return fmt.Errorf("unsupported check %s", e.Op)
		}
		for _, a := range e.Args {
			if !c.available(a) {
				return fmt.Errorf("unchecked operand of %s", e.Op)
			}
		}
		defer c.record(e)()
	}
	if n.Kind == "branch" {
		if !c.available(n.Cond) {
			return fmt.Errorf("unchecked condition")
		}
		if err := c.path(n.Yes); err != nil {
			return err
		}
		return c.path(n.No)
	}
	for _, e := range n.Values {
		if !c.available(e) {
			return fmt.Errorf("unchecked %s operand", n.Kind)
		}
	}
	return nil
}

// Structural equality suffices for pure expressions. Preserve call-site
// identity when a helper can occur inside a collection access.
func (p *Program) structuralCollectionChecks() bool {
	return p.Step == nil && len(p.Callees) == 0 && p.typedCollections()
}
