package core

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// maxReadDepth bounds how many calls a value of a package variable is followed
// through.
const maxReadDepth = 8

// reads looks for a way to write the memory that a package variable leads to.
// In the body of a generic function, by has the types that a call puts in place
// of its type parameters.
type reads struct {
	by    map[*types.TypeParam]types.Type
	depth int
}

// onlyReads reports whether nothing can write a variable through a value that
// was read from it.
func onlyReads(v ssa.Value) bool { return reads{}.only(v) }

// onlyReadsAt reports whether an address inside a variable is used only to read.
func onlyReadsAt(addr ssa.Value) bool { return reads{}.onlyAt(addr) }

func (r reads) shares(t types.Type) bool {
	if len(r.by) != 0 {
		if known := substitute(t, r.by); known != nil {
			t = known
		}
	}
	return shares(t)
}

func (r reads) onlyAt(addr ssa.Value) bool {
	for _, ref := range *addr.Referrers() {
		switch x := ref.(type) {
		case *ssa.DebugRef:
		case *ssa.UnOp:
			if x.Op != token.MUL || !r.only(x) {
				return false
			}
		case *ssa.IndexAddr:
			if x.X != addr || !r.onlyAt(x) {
				return false
			}
		case *ssa.FieldAddr:
			if !r.onlyAt(x) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func (r reads) only(v ssa.Value) bool {
	if !r.shares(v.Type()) {
		return true
	}
	for _, ref := range *v.Referrers() {
		ok := false
		switch x := ref.(type) {
		case *ssa.DebugRef, *ssa.BinOp:
			ok = true
		case *ssa.Lookup:
			ok = x.X == v && r.only(x)
		case *ssa.IndexAddr:
			ok = x.X == v && r.onlyAt(x)
		case *ssa.Slice:
			ok = x.X == v && r.only(x)
		case *ssa.Index:
			ok = r.only(x)
		case *ssa.Field:
			ok = r.only(x)
		case *ssa.Extract:
			ok = r.only(x)
		case *ssa.ChangeType:
			ok = r.only(x)
		case *ssa.Store:
			local, own := x.Addr.(*ssa.Alloc)
			ok = own && x.Val == v && r.onlyIn(local)
		case *ssa.Range:
			m, isMap := x.X.Type().Underlying().(*types.Map)
			ok = isMap && !r.shares(m.Elem())
		case *ssa.Call:
			if b, builtin := x.Call.Value.(*ssa.Builtin); builtin {
				ok = r.builtin(b.Name(), x.Call.Args, v)
			} else {
				ok = r.parameter(x, v)
			}
		}
		if !ok {
			return false
		}
	}
	return true
}

// builtin reports whether a builtin function only reads v, one of its arguments.
func (r reads) builtin(name string, args []ssa.Value, v ssa.Value) bool {
	switch name {
	case "len", "cap":
		return true
	case "append", "copy":
		// This copies the elements. The first argument is where they go.
		s, ok := v.Type().Underlying().(*types.Slice)
		return ok && len(args) == 2 && args[0] != v && !r.shares(s.Elem())
	}
	return false
}

// copiesElements reports whether f is a function of package maps that only reads
// its argument i, a map of type t, and hands out copies of its keys or elements.
// It returns the type of what it hands out.
func copiesElements(f *ssa.Function, i int, t types.Type) (types.Type, bool) {
	m, ok := t.Underlying().(*types.Map)
	if !ok || f.Pkg.Pkg.Path() != "maps" {
		return nil, false
	}
	switch f.Name() {
	case "Keys":
		return m.Key(), true
	case "Values", "All", "Clone":
		return m.Elem(), true
	case "Copy":
		return m.Elem(), i == 1
	}
	return nil, false
}

// binarySearch reports whether f is a function of package sort that reads its
// slice in a function literal.
func binarySearch(f *ssa.Function) bool {
	return f.Pkg.Pkg.Path() == "sort" && slices.Contains([]string{"SearchInts", "SearchStrings", "SearchFloat64s"}, f.Name())
}

// onlyIn reports whether a local variable with a copy of a value, such as
// plan := plans[name], is used only to read what the value leads to. The code can
// give the variable or its fields other values, since that is memory of its own.
func (r reads) onlyIn(addr ssa.Value) bool {
	for _, ref := range *addr.Referrers() {
		ok := false
		switch x := ref.(type) {
		case *ssa.DebugRef:
			ok = true
		case *ssa.Store:
			ok = x.Addr == addr
		case *ssa.UnOp:
			ok = x.Op == token.MUL && r.only(x)
		case *ssa.FieldAddr:
			ok = r.onlyIn(x)
		}
		if !ok {
			return false
		}
	}
	return true
}

// parameter reports whether the function that c calls only reads the slice or
// map v among its arguments, and passes it on only to such functions.
func (r reads) parameter(c *ssa.Call, v ssa.Value) bool {
	f := c.Call.StaticCallee()
	if f == nil || f.Parent() != nil || r.depth >= maxReadDepth {
		return false
	}
	inside := reads{depth: r.depth + 1}
	if origin := f.Origin(); origin != nil {
		args := slices.Clone(f.TypeArgs())
		for i, t := range args {
			if known := substitute(t, r.by); known != nil {
				args[i] = known
			}
		}
		inside.by = substitution(slices.Collect(origin.TypeParams().TypeParams()), args)
		if f = origin; inside.by == nil {
			return false
		}
	}
	if f.Pkg == nil {
		return false
	}
	if elem, known := copiesElements(f, slices.Index(c.Call.Args, v), v.Type()); known {
		return !r.shares(elem)
	}
	if binarySearch(f) {
		return true
	}
	buildPackage(f.Pkg)
	if len(f.Blocks) == 0 || len(f.Params) != len(c.Call.Args) {
		return false
	}
	for i, a := range c.Call.Args {
		if a == v && !inside.only(f.Params[i]) {
			return false
		}
	}
	return slices.Contains(c.Call.Args, v)
}
