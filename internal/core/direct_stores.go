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
	helpers := make([]effectSummary, len(p.Callees))
	for i, q := range p.Callees {
		helpers[i] = summarizeEffects(q)
		if !helpers[i].ScalarOnly {
			return fmt.Errorf("direct stores require scalar helpers")
		}
	}
	memory := &Expr{Op: "arg", Type: "[]uint64"}
	var indices []*Expr
	for i, e := range n.Checks {
		fail := func(msg string) error {
			if at, ok := p.locations.checks[e]; ok {
				return fmt.Errorf("%s:%d:%d: %s", at.File, at.Line, at.Column, msg)
			}
			return fmt.Errorf("direct check %d: %s", i, msg)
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
			if memory.Op == "store" && helpers[e.ID].MayPanic {
				return fail("fallible helper after first write")
			}
		default:
			if memory.Op == "store" && (divisionCheck(e) || signedShiftCheck(e)) {
				return fail("potential arithmetic failure after first write")
			}
		}
	}
	last := len(n.Values) - 1
	if memory.Op != "store" || !reflect.DeepEqual(memory, n.Values[last]) {
		return fmt.Errorf("direct stores must return the final slice version")
	}
	return nil
}

func containsExpr(es []*Expr, e *Expr) bool {
	return slices.ContainsFunc(es, func(x *Expr) bool { return reflect.DeepEqual(x, e) })
}
