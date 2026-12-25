package core

import (
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A function can pass a pointer to its own struct as an interface, as in
// binary.ReadUvarint(bytes.NewReader(b)). The type behind the interface is then
// known, so each method call in the callee has one target. knownInterfaces
// writes these targets into the SSA. The callee then borrows the struct as if
// its parameter were the pointer, and all checks for that apply.

type interfaceRewrite struct {
	concrete map[*ssa.Parameter]types.Type
	undone   []func()
	failed   bool
}

// borrowsInterface reports whether f is an ordinary function whose first
// parameter is an interface with methods. An error has a model of its own.
func borrowsInterface(f *ssa.Function) bool {
	if f == nil || !ordinaryFunction(f) {
		return false
	}
	t := f.Signature.Params().At(0).Type()
	return boxedInterfaceType(t) && !types.Identical(t, types.Universe.Lookup("error").Type()) && t.Underlying().(*types.Interface).NumMethods() != 0
}

// knownInterfaces changes f and the functions that it calls. It returns the
// type behind each interface parameter, and a function that restores the SSA. A
// parameter that gets structs of two types has no single target, so the
// result is then nil.
func knownInterfaces(f *ssa.Function) (map[*ssa.Parameter]types.Type, func()) {
	r := &interfaceRewrite{concrete: map[*ssa.Parameter]types.Type{}}
	r.function(f, f.Pkg, map[*ssa.Function]bool{}, 0)
	undo := func() {
		for _, restore := range slices.Backward(r.undone) {
			restore()
		}
	}
	if r.failed || len(r.concrete) == 0 {
		undo()
		return nil, func() {}
	}
	return r.concrete, undo
}

// function visits f, and the functions of the root's package pkg that it calls.
func (r *interfaceRewrite) function(f *ssa.Function, pkg *ssa.Package, seen map[*ssa.Function]bool, depth int) {
	if f == nil || f.Pkg == nil || seen[f] || depth >= 32 || r.failed {
		return
	}
	seen[f] = true
	buildBody(f)
	for _, b := range f.Blocks {
		for _, inst := range slices.Clone(b.Instrs) {
			c, ok := inst.(*ssa.Call)
			if !ok {
				continue
			}
			q := c.Call.StaticCallee()
			if q == nil {
				continue
			}
			bound := false
			if borrowsInterface(q) {
				// A constant, such as a nil pointer, has no referrers.
				if box, ok := c.Call.Args[0].(*ssa.MakeInterface); ok && len(*box.Referrers()) == 1 && structPointer(box.X.Type()) != nil && box.X.Referrers() != nil {
					r.replace(box, box.X)
				}
				if t := r.pointer(c.Call.Args[0]); t != nil {
					bound = true
					r.bind(q, t)
				}
			}
			if bound || q.Pkg == pkg {
				r.function(q, pkg, seen, depth+1)
			}
		}
	}
}

// pointer returns the type of the struct pointer that v is known to be.
func (r *interfaceRewrite) pointer(v ssa.Value) types.Type {
	if p, ok := v.(*ssa.Parameter); ok && r.concrete[p] != nil {
		return r.concrete[p]
	}
	if structPointer(v.Type()) != nil {
		return types.Unalias(v.Type())
	}
	return nil
}

// bind gives each method call on the first parameter of f its target.
func (r *interfaceRewrite) bind(f *ssa.Function, t types.Type) {
	buildBody(f)
	x := f.Params[0]
	if old := r.concrete[x]; old != nil {
		r.failed = r.failed || !types.Identical(old, t)
		return
	}
	r.concrete[x] = t
	for _, ref := range slices.Clone(*x.Referrers()) {
		if v, ok := ref.(*ssa.ChangeInterface); ok {
			r.replace(v, x)
		}
	}
	for _, ref := range *x.Referrers() {
		c, ok := ref.(*ssa.Call)
		if !ok || !c.Call.IsInvoke() || c.Call.Value != x {
			continue
		}
		m := f.Prog.LookupMethod(t, c.Call.Method.Pkg(), c.Call.Method.Name())
		if m == nil || m.Synthetic != "" {
			continue // Lowering rejects the call through the interface.
		}
		old := c.Call
		r.undone = append(r.undone, func() { c.Call = old })
		c.Call = ssa.CallCommon{Value: m, Args: append([]ssa.Value{x}, old.Args...)}
	}
}

// replace removes the conversion v and makes its users use x.
func (r *interfaceRewrite) replace(v ssa.Instruction, x ssa.Value) {
	b, from, refs := v.Block(), v.(ssa.Value), x.Referrers()
	instrs, oldRefs, oldUsers := b.Instrs, *refs, *from.Referrers()
	r.undone = append(r.undone, func() {
		b.Instrs, *refs, *from.Referrers() = instrs, oldRefs, oldUsers
	})
	b.Instrs = slices.DeleteFunc(slices.Clone(instrs), func(i ssa.Instruction) bool { return i == v })
	*refs = slices.DeleteFunc(slices.Clone(oldRefs), func(i ssa.Instruction) bool { return i == v })
	for _, user := range oldUsers {
		for _, operand := range user.Operands(nil) {
			if *operand == from {
				*operand = x
				r.undone = append(r.undone, func() { *operand = from })
				*refs = append(*refs, user)
			}
		}
	}
	*from.Referrers() = nil
}
