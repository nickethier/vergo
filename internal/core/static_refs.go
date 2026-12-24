package core

import (
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A function such as lookupCaseRange in the unicode package returns the address
// of an element of a fixed slice, or nil. In the model, such a pointer is the
// position of the element, or -1. Each read through it checks the position.

// staticRef is the fixed slice that a pointer leads into, and the package
// variables that it comes from.
type staticRef struct {
	table *data
	from  []*ssa.Global
}

// choice returns the element that v, whose value is a position, leads to.
func (r *staticRef) choice(v ssa.Value) *choice { return elements(r.table, v) }

// elements picks an element of d by the position in key.
func elements(d *data, key ssa.Value) *choice {
	out := &choice{key: key, index: true, other: d.part(int(d.length))}
	for i := range int(d.length) {
		out.keys = append(out.keys, constant.MakeInt64(int64(i)))
		out.cases = append(out.cases, d.part(i))
	}
	if n := len(out.cases); n > 0 {
		// The bounds check leaves only the last element.
		out.keys, out.cases, out.other = out.keys[:n-1], out.cases[:n-1], out.cases[n-1]
	}
	return out
}

// element returns the fixed slice that v is the address of an element of, and
// the index.
func (g *graph) element(v ssa.Value) (ref *staticRef, index ssa.Value) {
	x, ok := v.(*ssa.IndexAddr)
	if !ok || structPointer(x.Type()) == nil {
		return nil, nil
	}
	from := g.staticSources(x.X)
	c := g.choice(x.X)
	if len(from) == 0 || c == nil || c.key != nil || c.other.opaque || c.other.length == 0 || c.other.length > maxElements {
		return nil, nil
	}
	if _, ok := c.other.typ.Underlying().(*types.Slice); !ok {
		return nil, nil
	}
	return &staticRef{c.other, from}, x.Index
}

// refArgument returns the slice that a pointer argument leads into, and the
// model of the pointer.
func (l *lowering) refArgument(env bindings, v ssa.Value) (*staticRef, *Expr) {
	if ref := l.refs[v]; ref != nil {
		return ref, env[v]
	}
	if ref, index := l.element(v); ref != nil {
		return ref, l.positionValue(env, index)
	}
	return nil, nil
}

func (l *lowering) positionValue(env bindings, index ssa.Value) *Expr {
	e := l.value(env, index)
	if e != nil && e.Type != "int" {
		e = &Expr{Op: "convert", Type: "int", Args: []*Expr{e}}
	}
	return e
}

// refResult reports whether the only result of the function is always nil or
// the address of an element of one fixed slice.
func (l *lowering) refResult() *staticRef {
	results := l.f.Signature.Results()
	if len(l.graph.active) < 2 || results.Len() != 1 || structPointer(results.At(0).Type()) == nil {
		return nil
	}
	var found *staticRef
	for _, b := range l.f.Blocks {
		ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return)
		if !ok || nilConstant(ret.Results[0]) {
			continue
		}
		ref, _ := l.element(ret.Results[0])
		if ref == nil || found != nil && found.table.key() != ref.table.key() {
			return nil
		}
		found = ref
	}
	return found
}

// returnsElement reports whether f returns only a pointer to a struct, which is
// always nil or the address of an element. refResult looks at which element.
func returnsElement(f *ssa.Function) bool {
	results := f.Signature.Results()
	if f.Pkg == nil || results.Len() != 1 || structPointer(results.At(0).Type()) == nil {
		return false
	}
	buildPackage(f.Pkg)
	found := false
	for _, b := range f.Blocks {
		if ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok && !nilConstant(ret.Results[0]) {
			if _, ok := ret.Results[0].(*ssa.IndexAddr); !ok {
				return false
			}
			found = true
		}
	}
	return found
}

// indexesField reports whether f, or a function that it calls, uses its
// parameter i as the index of an array in a struct behind a pointer. Two
// computed indexes have no model, so a constant argument has to stay constant.
func indexesField(f *ssa.Function, i, depth int) bool {
	if f == nil || f.Pkg == nil || depth > 8 {
		return false
	}
	buildPackage(f.Pkg)
	if i >= len(f.Params) || len(f.Blocks) == 0 {
		return false
	}
	p := f.Params[i]
	for _, ref := range *p.Referrers() {
		switch x := ref.(type) {
		case *ssa.IndexAddr:
			if field, ok := x.X.(*ssa.FieldAddr); ok && x.Index == p {
				if _, param := field.X.(*ssa.Parameter); param {
					return true
				}
			}
		case *ssa.Call:
			for j, a := range x.Call.Args {
				if a == p && indexesField(x.Call.StaticCallee(), j, depth+1) {
					return true
				}
			}
		}
	}
	return false
}

// returnedRef is the model of a returned pointer into a fixed slice.
func (l *lowering) returnedRef(env bindings, v ssa.Value) *Expr {
	if nilConstant(v) {
		return noElement()
	}
	_, index := l.element(v)
	return l.positionValue(env, index)
}

func noElement() *Expr { return &Expr{Op: "const", Type: "int", Value: "-1"} }

// refTest lowers the comparison of a pointer into a fixed slice with nil.
func (l *lowering) refTest(env bindings, v *ssa.BinOp) *Expr {
	p, other := v.X, v.Y
	if nilConstant(p) {
		p, other = other, p
	}
	if l.refs[p] == nil || env[p] == nil || !nilConstant(other) || v.Op != token.EQL && v.Op != token.NEQ {
		return nil
	}
	return &Expr{Op: v.Op.String(), Type: "bool", Args: []*Expr{env[p], noElement()}}
}

// refCheck is the check of a read through a pointer into a fixed slice, which
// panics for nil.
func (l *lowering) refCheck(env bindings, inst ssa.Instruction) *Expr {
	var from ssa.Value
	switch x := inst.(type) {
	case *ssa.FieldAddr:
		from = x.X
	case *ssa.UnOp:
		from = x.X
	}
	ref := l.refs[from]
	if ref == nil || env[from] == nil {
		return nil
	}
	check, _ := l.boundsCheck(int(ref.table.length), env[from])
	return check
}

// readsParameter reports whether the function that c calls only reads the slice
// or map v among its arguments, and passes it on only to such functions.
func readsParameter(c *ssa.Call, v ssa.Value, depth int) bool {
	f := c.Call.StaticCallee()
	if f == nil || f.Pkg == nil || f.Parent() != nil || depth > 8 {
		return false
	}
	buildPackage(f.Pkg)
	if len(f.Blocks) == 0 || len(f.Params) != len(c.Call.Args) {
		return false
	}
	for i, a := range c.Call.Args {
		if a == v && !onlyReadsTo(f.Params[i], depth+1) {
			return false
		}
	}
	return slices.Contains(c.Call.Args, v)
}
