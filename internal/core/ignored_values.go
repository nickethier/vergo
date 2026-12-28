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
//
// The same holds for a context, a logger or a function that a constructor keeps.
// Such a parameter has no model at all, so its place gets a constant.

// opaqueType reports whether t is an interface, a function or a channel. The
// model of an error is a flag, which stays.
func opaqueType(t types.Type) bool {
	if isError(t) {
		return false
	}
	switch types.Unalias(t).(type) {
	case *types.TypeParam:
		return false
	}
	switch t.Underlying().(type) {
	case *types.Interface, *types.Signature, *types.Chan:
		return true
	}
	return false
}

// placeholder is the type that the model of a function has in the place of a
// parameter that it ignores.
const placeholder = "bool"

func placeholderValue() *Expr { return boolLiteral(false) }

// opaque reports whether a value of type t can be ignored although it is no
// pointer. Code from outside could use what a skipped field leads to.
func (s *skipSet) opaque(t types.Type) bool {
	return !s.unknown && !s.variants.covers(t) && opaqueType(t) && s.any()
}

// opaqueMade reports whether v makes an opaque value out of others, which have a
// model of their own. That cannot panic.
func (s *skipSet) opaqueMade(v ssa.Value) bool {
	switch v := v.(type) {
	case *ssa.MakeInterface, *ssa.ChangeInterface, *ssa.ChangeType, *ssa.MakeClosure:
		return s.opaque(v.Type())
	case *ssa.Call:
		f := v.Call.StaticCallee()
		return s.opaque(v.Type()) && f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "context" && (f.Name() == "Background" || f.Name() == "TODO")
	}
	return false
}

// capturedOnly reports whether a is only set, and otherwise used by functions
// that nothing calls.
func capturedOnly(a *ssa.Alloc, found map[ssa.Value]bool) bool {
	captured := false
	for _, ref := range *a.Referrers() {
		switch v := ref.(type) {
		case *ssa.Store:
			if v.Addr != a {
				return false
			}
		case *ssa.MakeClosure:
			if !found[v] {
				return false
			}
			captured = true
		default:
			return false
		}
	}
	return captured
}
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
	for i, x := range f.Params {
		if !root && s.replaceable(f, i) {
			found[x] = true
		}
	}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.Alloc:
				// A new struct that the code only sets and passes on.
				if structPointer(v.Type()) != nil && !s.unknown && !s.older {
					found[v] = true
				}
			case *ssa.FieldAddr:
				if a, ok := v.X.(*ssa.Alloc); ok && found[a] {
					found[v] = true
				}
			case *ssa.Phi:
				if pointer(v) || s.opaque(v.Type()) {
					found[v] = true
				}
			case *ssa.MakeInterface, *ssa.ChangeInterface, *ssa.ChangeType, *ssa.MakeClosure, *ssa.Call:
				if v := v.(ssa.Value); s.opaqueMade(v) {
					found[v] = true
				}
			case *ssa.UnOp:
				if _, variable := v.X.(*ssa.Global); variable && v.Op == token.MUL && (pointer(v) || s.opaque(v.Type())) {
					found[v] = true
				}
			case *ssa.BinOp:
				if (v.Op == token.EQL || v.Op == token.NEQ) && (pointer(v.X) && pointer(v.Y) || s.opaque(v.X.Type()) && (isNil(v.X) || isNil(v.Y))) {
					found[v] = true
				}
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for v := range found {
			addr, field := v.(*ssa.FieldAddr)
			if field && !found[addr.X] || slices.ContainsFunc(*v.Referrers(), func(use ssa.Instruction) bool { return !s.ignores(f, use, v, found, active) }) {
				delete(found, v)
				changed = true
			}
		}
	}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			a, ok := inst.(*ssa.Alloc)
			if !ok {
				continue
			}
			if found[a] {
				s.any() // Only this rule leaves out a struct.
			} else if capturedOnly(a, found) {
				found[a] = true
			}
		}
	}
	return found
}

// ignores reports whether use has no effect besides passing v on.
func (s *skipSet) ignores(f *ssa.Function, use ssa.Instruction, v ssa.Value, found map[ssa.Value]bool, active map[*ssa.Function]bool) bool {
	switch use := use.(type) {
	case *ssa.Phi, *ssa.BinOp, *ssa.MakeInterface, *ssa.ChangeInterface, *ssa.ChangeType, *ssa.FieldAddr:
		return found[use.(ssa.Value)]
	case *ssa.If:
		at, join := emptyBranch(use, found)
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
		if use.Val != v {
			return setsNew(v)
		}
		addr, ok := use.Addr.(*ssa.FieldAddr)
		return ok && use.Addr != v && s.skips(addr) && s.settable(f, addr)
	case *ssa.Call:
		n := len(use.Call.Args) - 1
		for i, x := range use.Call.Args {
			if x == v && !s.ignoresArgument(use, i, active) && !(i == n && n > 0 && s.ignoresLast(use, active)) {
				return false
			}
		}
		return use.Call.Value != v
	}
	return false
}

// setsNew reports whether a store to addr sets a new struct or a field of one.
// Any other pointer, such as a parameter, leads to something that others see.
func setsNew(addr ssa.Value) bool {
	if f, ok := addr.(*ssa.FieldAddr); ok {
		addr = f.X
	}
	_, ok := addr.(*ssa.Alloc)
	return ok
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

// replaceable reports whether a constant can take the place of parameter i of f,
// if f ignores it. A pointer in the last place is left out instead, unless it is
// the only parameter.
func (s *skipSet) replaceable(f *ssa.Function, i int) bool {
	x := f.Params[i]
	if s.opaque(x.Type()) {
		return true
	}
	_, pointer := x.Type().Underlying().(*types.Pointer)
	return pointer && !s.unknown && !s.values && (i == 0 || i != len(f.Params)-1) && (i != 0 || f.Signature.Recv() == nil) &&
		(len(*x.Referrers()) != 0 || i != 0 && structPointer(x.Type()) != nil) && // The others have an older model.
		s.any()
}

// ignoredArgument reports whether argument i of c goes only into skipped fields,
// and a constant takes its place.
func (l *lowering) ignoredArgument(c *ssa.Call, i int) bool {
	return l.skips != nil && l.skips.ignoresArgument(c, i, map[*ssa.Function]bool{l.f: true})
}

// ignoresFirst reports whether f gets a constant for its first parameter.
func (s *skipSet) ignoresFirst(f *ssa.Function) bool {
	if s == nil || len(f.Params) == 0 {
		return false
	}
	buildBody(f)
	return len(f.Blocks) != 0 && s.replaceable(f, 0) && s.findIgnored(f, false, map[*ssa.Function]bool{})[f.Params[0]]
}

// ignoresArgument reports whether the function that c calls ignores argument i.
func (s *skipSet) ignoresArgument(c *ssa.Call, i int, active map[*ssa.Function]bool) bool {
	f := c.Call.StaticCallee()
	if s == nil || f == nil || f.Pkg == nil || f.Parent() != nil || f.TypeParams().Len() != 0 || active[f] || len(active) >= 32 || len(f.Params) != len(c.Call.Args) {
		return false
	}
	buildBody(f)
	return len(f.Blocks) != 0 && s.replaceable(f, i) && s.findIgnored(f, false, active)[f.Params[i]]
}

// emptyBranch returns the side of v that only makes ignored values before it
// meets the other one, and the block where they meet.
func emptyBranch(v *ssa.If, ignored map[ssa.Value]bool) (at, join *ssa.BasicBlock) {
	for i, b := range v.Block().Succs {
		idle := !slices.ContainsFunc(b.Instrs[:len(b.Instrs)-1], func(inst ssa.Instruction) bool {
			made, ok := inst.(ssa.Value)
			return !ok || !ignored[made]
		})
		if idle && len(b.Preds) == 1 && len(b.Succs) == 1 && b.Succs[0] == v.Block().Succs[1-i] {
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
	// The model describes a writing method only for a receiver that is not nil.
	return newStruct(root) || (hasPointerReceiver(f.Signature) || borrowsStruct(f)) && root == f.Params[0] && (s.writesModeled(f) || s.any())
}

// writesModeled reports whether the method f stores to a receiver field that is
// not skipped.
func (s *skipSet) writesModeled(f *ssa.Function) bool {
	return slices.ContainsFunc(receiverWrites(f, map[*ssa.Function]bool{}), func(path []int) bool {
		t := f.Params[0].Type().Underlying().(*types.Pointer).Elem()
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

// storeSame handles inst in a method that writes only to skipped fields. The
// model needs a write that it can show, so a field gets the value that it has.
func (l *lowering) storeSame(env bindings, inst ssa.Instruction, stores *[]ReceiverStore) error {
	store, ok := inst.(*ssa.Store)
	if !ok || !l.p.WritableReceiver || len(receiverPath(store.Addr, l.f.Params[0])) == 0 || l.skips.writesModeled(l.f) {
		return nil
	}
	recv := env[l.f.Params[0]]
	for i, f := range l.p.Records[l.p.Inputs[0]].Fields {
		if f.Type == "string" || scalarType(f.Type) {
			val := l.field(recv, i)
			env[l.f.Params[0]] = l.updateRecord(recv, []int{i}, val)
			*stores = append(*stores, ReceiverStore{Field: i, Value: val})
			return nil
		}
	}
	return l.fail(inst, "a method that writes only to fields without a model needs a field of a number, a Boolean or a string")
}
