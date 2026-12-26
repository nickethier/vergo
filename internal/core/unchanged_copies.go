package core

import (
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Go code often gets a struct as an argument, and a loop reads its fields:
//
//	func (o *Order) Add(l Line) {
//		for i := range o.Lines {
//			if o.Lines[i].SKU == l.SKU { ... }
//		}
//		o.Lines = append(o.Lines, l)
//	}
//
// SSA then copies l to a variable before the loop. If nothing changes that
// variable afterwards, every pass finds the argument in it, so the loop does not
// have to keep it.

// unchangedCopy returns the parameter that v holds from the start of the function
// to its end, if v is such a variable. It is nil where the loop can keep v as a
// local struct, which is the older model.
func (l *lowering) unchangedCopy(v ssa.Value) *ssa.Parameter {
	a, ok := v.(*ssa.Alloc)
	if !ok || a.Heap || a.Block() != l.f.Blocks[0] || l.structs[a] != 0 || l.p.Writable || l.p.hasMemory() ||
		!l.p.WritableReceiver && !l.p.ReadOnlyReceiver && !l.pointers || l.shared[a] || structPointer(a.Type()) == nil {
		return nil
	}
	var from *ssa.Parameter
	for _, ref := range *a.Referrers() {
		switch x := ref.(type) {
		case *ssa.Store:
			p, ok := x.Val.(*ssa.Parameter)
			if !ok || x.Addr != a || x.Block() != l.f.Blocks[0] || from != nil {
				return nil
			}
			from = p
		case *ssa.UnOp:
		case *ssa.FieldAddr:
			if !neverChanged(x) {
				return nil
			}
		default:
			return nil
		}
	}
	return from
}

// neverChanged reports whether nothing can change the memory at addr through addr.
func neverChanged(addr ssa.Value) bool {
	return localAccesses(addr, true) && !slices.ContainsFunc(*addr.Referrers(), func(ref ssa.Instruction) bool {
		switch x := ref.(type) {
		case *ssa.UnOp:
			return false
		case *ssa.FieldAddr:
			return !neverChanged(x)
		case *ssa.IndexAddr:
			return !neverChanged(x)
		}
		return true
	})
}

// bindCopies gives a pass the variables that liveAfterPhis left out.
func (l *lowering) bindCopies(env bindings) {
	for _, inst := range l.f.Blocks[0].Instrs {
		if a, ok := inst.(*ssa.Alloc); ok {
			if p := l.unchangedCopy(a); p != nil {
				env[a] = l.value(env, p)
			}
		}
	}
}
