package core

import (
	"reflect"

	"golang.org/x/tools/go/ssa"
)

// A pair loop cuts the CFG at one natural header. Each transition carries
// the scalar registers followed by canonical snapshots in argument order.
// Identity is immutable, so redispatch at every visit uses the original IDs.
func (l *lowering) planPairLoop() error {
	var header *ssa.BasicBlock
	for _, b := range l.f.Blocks {
		for _, s := range b.Succs {
			if s.Dominates(b) {
				if header != nil && header != s {
					return l.fail(s.Instrs[0], "multiple memory loop headers")
				}
				header = s
			}
		}
	}
	if header == nil {
		return nil
	}
	features := l.p.capabilities()
	if err := l.planLoops([]*ssa.BasicBlock{header}); err != nil {
		return err
	}
	l.p.FailureState = true
	l.p.Version = wireVersion(features | explicitFuel)
	l.p.Slots = append(l.p.Slots, l.p.Inputs[2:4]...)
	return nil
}

func (l *lowering) pairSlots(env bindings) [2]*Expr {
	for i, v := range l.loops.phases[0].slots {
		if v != nil {
			env[v] = &Expr{Op: "slot", Type: l.p.Slots[i], ID: i}
		}
	}
	var states [2]*Expr
	for i, obj := range l.objects {
		states[i] = snapshotArg(i, l.p.Inputs[2])
		if obj != absent {
			states[i] = &Expr{Op: "slot", Type: l.p.Inputs[2], ID: len(l.p.Slots) - 2 + obj}
		}
	}
	return states
}

// A bounds check carries its own pre-access window. Validate the chain
// on each path so neither an old window nor a later store can be reported
// on failure. Integer arithmetic uses machine wrapping in this layout.
func currentWindow(n *Node, memory *Expr) bool {
	for _, e := range n.Checks {
		switch operationCheck(e) {
		case checkInt:
		case checkDivisor:
			if divisionCheck(e) {
				return false
			}
		case checkRead, checkWrite:
			if !reflect.DeepEqual(e.Args[0], memory) {
				return false
			}
			if e.Op == "store" {
				memory = e
			}
		default:
			return false
		}
	}
	if n.Kind == "branch" {
		return currentWindow(n.Yes, memory) && currentWindow(n.No, memory)
	}
	return n.Kind != "panic" && reflect.DeepEqual(n.Values[len(n.Values)-1], memory)
}
