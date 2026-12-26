package core

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A pointer that only goes into skipped fields has no effect that the model
// could describe, as with the location in
//
//	func (t *Time) setLoc(loc *Location) {
//		if loc == &utcLoc {
//			loc = nil
//		}
//		t.stripMono()
//		t.loc = loc
//	}
//
// ignoredValues finds such pointers, and the tests that only choose between
// them. Lowering leaves them out. None of these instructions can panic. The
// parameters of a root stay, because the author of a contract sees them.
func (s *skipSet) ignoredValues(f *ssa.Function, root bool) map[ssa.Value]bool {
	if s == nil {
		return nil
	}
	return s.findIgnored(f, root, map[*ssa.Function]bool{})
}

func (s *skipSet) findIgnored(f *ssa.Function, root bool, active map[*ssa.Function]bool) map[ssa.Value]bool {
	active[f] = true
	defer delete(active, f)
	found := map[ssa.Value]bool{}
	pointer := func(v ssa.Value) bool {
		_, ok := v.Type().Underlying().(*types.Pointer)
		return ok
	}
	if n := len(f.Params) - 1; n > 0 && !root && pointer(f.Params[n]) {
		found[f.Params[n]] = true
	}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.Phi:
				if pointer(v) {
					found[v] = true
				}
			case *ssa.UnOp:
				if _, variable := v.X.(*ssa.Global); variable && v.Op == token.MUL && pointer(v) {
					found[v] = true
				}
			case *ssa.BinOp:
				if (v.Op == token.EQL || v.Op == token.NEQ) && pointer(v.X) && pointer(v.Y) {
					found[v] = true
				}
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for v := range found {
			if slices.ContainsFunc(*v.Referrers(), func(use ssa.Instruction) bool { return !s.ignores(f, use, v, found, active) }) {
				delete(found, v)
				changed = true
			}
		}
	}
	return found
}

// ignores reports whether use has no effect besides passing v on.
func (s *skipSet) ignores(f *ssa.Function, use ssa.Instruction, v ssa.Value, found map[ssa.Value]bool, active map[*ssa.Function]bool) bool {
	switch use := use.(type) {
	case *ssa.Phi, *ssa.BinOp:
		return found[use.(ssa.Value)]
	case *ssa.If:
		at, join := emptyBranch(use)
		if at == nil {
			return false
		}
		for _, inst := range join.Instrs {
			if phi, ok := inst.(*ssa.Phi); ok && !found[phi] {
				return false
			}
		}
		return true
	case *ssa.Store:
		addr, ok := use.Addr.(*ssa.FieldAddr)
		return ok && use.Val == v && s.skips(addr) && s.settable(f, addr)
	case *ssa.Call:
		n := len(use.Call.Args) - 1
		return n > 0 && slices.Index(use.Call.Args, v) == n && s.ignoresLast(use, active)
	}
	return false
}

// ignoresLast reports whether the function that c calls ignores its last
// argument.
func (s *skipSet) ignoresLast(c *ssa.Call, active map[*ssa.Function]bool) bool {
	f := c.Call.StaticCallee()
	if s == nil || f == nil || f.Pkg == nil || f.Parent() != nil || f.TypeParams().Len() != 0 || active[f] || len(active) >= 32 || len(f.Params) < 2 || len(f.Params) != len(c.Call.Args) {
		return false
	}
	if _, ok := f.Params[len(f.Params)-1].Type().Underlying().(*types.Pointer); !ok {
		return false
	}
	buildBody(f)
	return len(f.Blocks) != 0 && s.findIgnored(f, false, active)[f.Params[len(f.Params)-1]]
}

// emptyBranch returns the side of v that does nothing before it meets the
// other one, and the block where they meet.
func emptyBranch(v *ssa.If) (at, join *ssa.BasicBlock) {
	for i, b := range v.Block().Succs {
		if len(b.Instrs) == 1 && len(b.Preds) == 1 && len(b.Succs) == 1 && b.Succs[0] == v.Block().Succs[1-i] {
			return b, b.Succs[0]
		}
	}
	return nil, nil
}

// skips reports whether addr is the address of a skipped field.
func (s *skipSet) skips(addr *ssa.FieldAddr) bool {
	holder := addr.X.Type().Underlying().(*types.Pointer).Elem()
	return s.covers(holder) && !s.models(holder, holder.Underlying().(*types.Struct).Field(addr.Field).Type())
}

// settable reports whether taking the address addr in f cannot panic.
func (s *skipSet) settable(f *ssa.Function, addr *ssa.FieldAddr) bool {
	root, _ := addressPath(addr)
	if _, made := root.(*ssa.Alloc); made {
		return true
	}
	if s.values {
		return false // As a value, a pointer that a call returned may be nil.
	}
	// The model describes a writing method only for a receiver that is not nil. It
	// needs a write that it can show.
	return newStruct(root) || hasPointerReceiver(f.Signature) && root == f.Params[0] && s.writesModeled(f)
}

// writesModeled reports whether the method f stores to a receiver field that is
// not skipped.
func (s *skipSet) writesModeled(f *ssa.Function) bool {
	return slices.ContainsFunc(receiverWrites(f, map[*ssa.Function]bool{}), func(path []int) bool {
		t := f.Signature.Recv().Type().Underlying().(*types.Pointer).Elem()
		for _, i := range path {
			field := t.Underlying().(*types.Struct).Field(i).Type()
			if s.covers(t) && !s.models(t, field) {
				return false
			}
			t = field
		}
		return true
	})
}
