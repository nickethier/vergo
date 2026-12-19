package core

import (
	"reflect"

	"golang.org/x/tools/go/ssa"
)

// A memory loop cuts the CFG at one natural header. Each transition carries
// the scalar registers followed by canonical snapshots in argument order.
// Identity is immutable, so redispatch at every visit uses the original IDs.
func (l *lowering) planMemoryLoop() error {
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
	w := l.p.MemoryWidth()
	if err := l.planLoops([]*ssa.BasicBlock{header}); err != nil {
		return err
	}
	l.p.FailureState = true
	if features.has(pairSnapshots) {
		l.p.Version = wireVersion(features | explicitFuel)
	} else {
		l.p.Version = wireVersion(recordSnapshots)
	}
	l.p.Slots = append(l.p.Slots, l.p.Inputs[w:2*w]...)
	return nil
}

func (l *lowering) memoryBindings(count int, step bool) bindings {
	env := bindings{}
	w := len(l.objects)
	for i, x := range l.f.Params[count:] {
		id := i + 2*w
		env[x] = &Expr{Op: "arg", Type: l.p.Inputs[id], ID: id}
	}
	if step {
		for i, v := range l.loops.phases[0].slots {
			if v != nil {
				env[v] = &Expr{Op: "slot", Type: l.p.Slots[i], ID: i}
			}
		}
	}
	for i, obj := range l.objects {
		val := &Expr{Op: "arg", Type: l.store.elem, ID: i + w}
		if step && obj != absent {
			val = &Expr{Op: "slot", Type: l.store.elem, ID: len(l.p.Slots) - w + obj}
		}
		env[l.store.cells[i]] = val
	}
	return env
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
