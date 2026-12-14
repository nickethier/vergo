package core

import (
	"fmt"
	"reflect"
	"slices"
)

// A failed optional result has no post-state. Only admit straight-line
// stores when every possibly failing access precedes the first write.
// Recheck memory versions after deserialization, where equal expressions
// no longer share pointers.
func validateDirectStores(p *Program) error {
	n := p.Entry
	if n.Kind != "return" || len(p.Callees) != 0 || !sliceTransformer(p) {
		return fmt.Errorf("direct stores require a straight-line slice transformer")
	}
	memory := &Expr{Op: "arg", Type: "[]uint64"}
	var reads []*Expr
	for i, e := range n.Checks {
		if e.Op != "read" && e.Op != "store" || !reflect.DeepEqual(e.Args[0], memory) {
			return fmt.Errorf("direct access %d requires the current slice version", i)
		}
		index := e.Args[1]
		if index.Op != "arg" && index.Op != "const" {
			return fmt.Errorf("direct slice index must be an argument or constant")
		}
		if memory.Op == "store" && !slices.ContainsFunc(reads, func(r *Expr) bool { return reflect.DeepEqual(r.Args[1], index) }) {
			msg := "unchecked slice index after first write"
			if at, ok := p.locations.checks[e]; ok {
				return fmt.Errorf("%s:%d:%d: %s", at.File, at.Line, at.Column, msg)
			}
			return fmt.Errorf("direct access %d: %s", i, msg)
		}
		if e.Op == "read" {
			reads = append(reads, e)
			continue
		}
		value := e.Args[2]
		if value.Op != "const" && !slices.ContainsFunc(reads, func(r *Expr) bool { return reflect.DeepEqual(r, value) }) {
			return fmt.Errorf("direct store %d requires a constant or preceding load", i)
		}
		memory = e
	}
	if memory.Op != "store" || !reflect.DeepEqual(memory, n.Values[0]) {
		return fmt.Errorf("direct stores must return the final slice version")
	}
	return nil
}
