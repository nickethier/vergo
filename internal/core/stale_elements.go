package core

import (
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Go reads an element through its address when the program follows the pointer,
// but the model keeps the element from when the program took the address. The two
// agree unless something overwrites the element in between, as in
//
//	p := &xs[0]
//	xs = append(xs[:0], x)
//	return p.N
//
// checkElementReads rejects such a function.
func (l *lowering) checkElementReads() error {
	var writes []*ssa.Call
	var stores []*ssa.Store // to an element of a slice that a struct holds
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			if c, ok := inst.(*ssa.Call); ok {
				writes = append(writes, c)
			}
			if s, ok := inst.(*ssa.Store); ok {
				if a := storedElement(s); a != nil && heldBy(a.X) != nil {
					stores = append(stores, s)
				}
			}
		}
	}
	if len(writes)+len(stores) == 0 {
		return nil
	}
	known := map[types.Type]*elementWrites{}
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			a, ok := inst.(*ssa.IndexAddr)
			if !ok {
				continue
			}
			s, ok := a.X.Type().Underlying().(*types.Slice)
			if !ok {
				continue
			}
			reads := addressReads(a, nil)
			var later []*ssa.Call // the calls that can run after a
			if len(reads) != 0 {
				for _, w := range writes {
					if runsAfter(w, a, a) {
						later = append(later, w)
					}
				}
			}
			for _, read := range reads {
				for _, w := range stores {
					to := storedElement(w)
					if heldKey(to.X) == heldKey(a.X) || !types.Identical(to.X.Type().Underlying(), s) {
						continue // indexedAccess reads the current element.
					}
					if runsAfter(w, a, a) && runsAfter(read, w, a) {
						return l.fail(read, "read through the address of an element that a store may have overwritten").because(errStale)
					}
				}
				for _, w := range later {
					if !runsAfter(read, w, a) {
						continue
					}
					found := known[s.Elem()]
					if found == nil {
						found = &elementWrites{elem: s.Elem(), code: l.code()}
						found.visit(l.f)
						known[s.Elem()] = found
					}
					if found.overwrites(w) {
						return l.fail(read, staleElement).because(errStale)
					}
				}
			}
		}
	}
	return nil
}

const staleElement = "read through the address of an element that a call may have overwritten"

// addressReads lists the instructions that use addr or the address of a part of it.
func addressReads(addr ssa.Value, out []ssa.Instruction) []ssa.Instruction {
	for _, ref := range *addr.Referrers() {
		switch v := ref.(type) {
		case *ssa.FieldAddr:
			out = addressReads(v, out)
		case *ssa.IndexAddr:
			out = addressReads(v, out)
		case *ssa.DebugRef:
		default:
			out = append(out, ref)
		}
	}
	return out
}

// runsAfter reports whether to can run after from without another run of a, which
// dominates both or is from.
func runsAfter(to, from, a ssa.Instruction) bool {
	position := func(i ssa.Instruction) int { return slices.Index(i.Block().Instrs, i) }
	if from != a && from.Block() == a.Block() && position(from) < position(a) {
		return false // a comes next.
	}
	if from.Block() == to.Block() && position(from) < position(to) {
		return true
	}
	seen := make([]bool, len(a.Parent().Blocks))
	seen[a.Block().Index] = true
	pending := slices.Clone(from.Block().Succs)
	for len(pending) != 0 {
		b := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if b == to.Block() && (b != a.Block() || position(to) < position(a)) {
			return true
		}
		if !seen[b.Index] {
			seen[b.Index] = true
			pending = append(pending, b.Succs...)
		}
	}
	return false
}

// elementWrites describes what a function and those that it calls do to slices
// with elements of one type.
type elementWrites struct {
	elem     types.Type
	code     *codeIndex
	shortens bool // takes xs[a:b], so an append can write over elements
}

func (w *elementWrites) slice(t types.Type) bool {
	s, ok := t.Underlying().(*types.Slice)
	return ok && types.Identical(s.Elem(), w.elem)
}

// changesElements reports whether inst is one of the instructions that visit and
// overwrites look for, for any type of element.
func changesElements(inst ssa.Instruction) bool {
	switch v := inst.(type) {
	case *ssa.Slice:
		return v.High != nil
	case *ssa.Store:
		return sliceElement(v.Addr) != nil
	case *ssa.Call:
		_, ok := v.Call.Value.(*ssa.Builtin)
		return ok
	}
	return false
}

func (w *elementWrites) visit(f *ssa.Function) {
	w.shortens = w.code.changes(f, map[*ssa.Function]bool{}, func(inst ssa.Instruction) bool {
		s, ok := inst.(*ssa.Slice)
		return ok && s.High != nil && w.slice(s.X.Type())
	})
}

// overwrites reports whether c can change an element that a slice already has.
func (w *elementWrites) overwrites(c *ssa.Call) bool {
	writes := func(inst ssa.Instruction) bool {
		switch v := inst.(type) {
		case *ssa.Store:
			a := sliceElement(v.Addr)
			return a != nil && w.slice(a.X.Type())
		case *ssa.Call:
			b, ok := v.Call.Value.(*ssa.Builtin)
			if !ok || len(v.Call.Args) == 0 || !w.slice(v.Call.Args[0].Type()) {
				return false
			}
			switch b.Name() {
			case "append":
				return w.shortens
			case "copy", "clear":
				return true
			}
		}
		return false
	}
	return writes(c) || w.code.changes(c.Call.StaticCallee(), map[*ssa.Function]bool{}, writes)
}

// changes reports whether found holds for one of the instructions that
// changesElements accepts, in f or in a function that f names, directly or not.
func (x *codeIndex) changes(f *ssa.Function, seen map[*ssa.Function]bool, found func(ssa.Instruction) bool) bool {
	if f == nil || seen[f] {
		return false
	}
	seen[f] = true
	n := x.elementNotes(f)
	return slices.ContainsFunc(n.changes, found) || slices.ContainsFunc(n.callees, func(g *ssa.Function) bool { return x.changes(g, seen, found) })
}
