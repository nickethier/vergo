package core

import (
	"fmt"
	"reflect"
	"slices"
)

// A failed optional result has no post-state. Once a store has committed,
// only allow operations known to succeed. A checked index remains valid
// across versions because a store preserves the window length.
func validateDirectStores(p *Program) error {
	n := p.Entry
	if n.Kind != "return" || !p.Writable || !slices.Contains(p.Results, "[]uint64") {
		return fmt.Errorf("direct stores require straight-line control")
	}
	for _, q := range p.Callees {
		if !pureScalar(q) {
			return fmt.Errorf("direct stores require scalar helpers")
		}
	}
	memory := &Expr{Op: "arg", Type: "[]uint64"}
	var indices, checked []*Expr
	// JSON does not retain pointer sharing. Stop at any previously checked
	// value, including a load from an earlier version saved in a Go local.
	var available func(*Expr) bool
	available = func(e *Expr) bool {
		switch e.Op {
		case "read", "store", "call", "/", "%":
			return containsExpr(checked, e)
		}
		if signedShiftCheck(e) {
			return containsExpr(checked, e)
		}
		for _, a := range e.Args {
			if !available(a) {
				return false
			}
		}
		return true
	}
	for i, e := range n.Checks {
		fail := func(msg string) error {
			if at, ok := p.locations.checks[e]; ok {
				return fmt.Errorf("%s:%d:%d: %s", at.File, at.Line, at.Column, msg)
			}
			return fmt.Errorf("direct check %d: %s", i, msg)
		}
		for _, a := range e.Args {
			if !available(a) {
				return fail("missing preceding check for operand")
			}
		}
		switch e.Op {
		case "read", "store":
			if !reflect.DeepEqual(e.Args[0], memory) {
				return fail("direct access requires the current slice version")
			}
			index := e.Args[1]
			if !containsExpr(indices, index) {
				if memory.Op == "store" {
					return fail("unchecked slice index after first write")
				}
				if e.Op == "store" {
					return fail("missing bounds check before store")
				}
				indices = append(indices, index)
			}
			if e.Op == "store" {
				memory = e
			}
		case "call":
			q := p.Callees[e.ID]
			if memory.Op == "store" && (mayPanic(q) || riskyArithmetic(q)) {
				return fail("fallible helper after first write")
			}
		default:
			if memory.Op == "store" && (divisionCheck(e) || signedShiftCheck(e)) {
				return fail("potential arithmetic failure after first write")
			}
		}
		checked = append(checked, e)
	}
	last := len(n.Values) - 1
	if memory.Op != "store" || !reflect.DeepEqual(memory, n.Values[last]) {
		return fmt.Errorf("direct stores must return the final slice version")
	}
	for _, e := range n.Values[:last] {
		if !available(e) {
			return fmt.Errorf("missing preceding check for return value")
		}
	}
	return nil
}

func containsExpr(es []*Expr, e *Expr) bool {
	return slices.ContainsFunc(es, func(x *Expr) bool { return reflect.DeepEqual(x, e) })
}

// A deserialized helper might have lost its check while retaining the
// operation in a return or branch expression. Check those uses as well.
func riskyArithmetic(p *Program) bool {
	return visitExpressions(p, func(e *Expr) bool {
		if signedShiftCheck(e) {
			_, safe := smallBound(p, e.Args[1])
			return !safe
		}
		return divisionCheck(e)
	}) || slices.ContainsFunc(p.Callees, riskyArithmetic)
}
