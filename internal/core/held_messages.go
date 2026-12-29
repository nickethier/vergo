package core

import (
	"cmp"
	"go/constant"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// HeldEnum is an enum in a Protobuf message, with one name for each value.
type HeldEnum struct {
	Type   string // Go source
	Values []HeldConstant
}

// HeldConstant is a declared value of an enum.
type HeldConstant struct {
	Value                   int64
	Path, PackageName, Name string
}

// protobufMessage reports whether t has the methods of a Protobuf message, or is
// a type made from one, which only has its fields.
func protobufMessage(t types.Type) bool {
	named, ok := types.Unalias(t).(*types.Named)
	if !ok || !isStruct(named) {
		return false
	}
	for f := range named.Underlying().(*types.Struct).Fields() {
		if implField(f) {
			return true
		}
	}
	obj, _, _ := types.LookupFieldOrMethod(types.NewPointer(named), true, nil, "ProtoMessage")
	_, ok = obj.(*types.Func)
	return ok
}

// libraryField reports whether a field of a message belongs to the Protobuf
// library.
func libraryField(t types.Type, f *types.Var) bool {
	if strings.HasPrefix(f.Name(), "XXX_") {
		return protobufMessage(t)
	}
	return implField(f) || !f.Exported() && protobufMessage(t)
}

// implField reports whether only the Protobuf library has the type of f.
func implField(f *types.Var) bool {
	named, ok := types.Unalias(f.Type()).(*types.Named)
	return ok && !f.Exported() && !f.Embedded() && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "google.golang.org/protobuf/internal/impl"
}

// findMessages looks for Protobuf messages in the inputs of the rules in p. It
// lists what a oneof field can hold, because the types for this belong to the
// package of the message, and the names of enum values.
func (h *HeldTypes) findMessages(p *packages.Package, names map[string]string) {
	seen := map[types.Type]bool{}
	// write returns a type as source for a file in p, or nothing.
	write := func(t types.Type) string {
		w := sourceWriter{path: p.PkgPath, names: names, imports: map[string]string{}, ok: true}
		text := w.write(t)
		if !w.ok {
			return ""
		}
		for path, name := range w.imports {
			h.Imports[path] = name
		}
		return text
	}
	var visit func(t types.Type, message bool)
	visit = func(t types.Type, message bool) {
		t = types.Unalias(t)
		if seen[t] || len(seen) > 1<<12 {
			return
		}
		named, _ := t.(*types.Named)
		if named != nil {
			seen[t] = true // Only a named type can contain itself.
		}
		switch u := t.Underlying().(type) {
		case *types.Struct:
			message = protobufMessage(t)
			for f := range u.Fields() {
				if !libraryField(t, f) {
					visit(f.Type(), message)
				}
			}
		case *types.Pointer:
			visit(u.Elem(), message)
		case *types.Slice:
			visit(u.Elem(), message)
		case *types.Array:
			visit(u.Elem(), message)
		case *types.Map:
			visit(u.Elem(), message)
		case *types.Signature:
			for v := range u.Results().Variables() {
				visit(v.Type(), false)
			}
		case *types.Basic:
			if message && named != nil && u.Kind() == types.Int32 {
				h.addEnum(named, write)
			}
		case *types.Interface:
			if !message {
				for m := range u.Methods() {
					visit(m.Signature(), false)
				}
				return
			}
			if named == nil || named.Obj().Exported() || named.Obj().Pkg() == nil {
				return
			}
			scope := named.Obj().Pkg().Scope()
			for _, name := range scope.Names() {
				obj, ok := scope.Lookup(name).(*types.TypeName)
				if !ok || !obj.Exported() || obj.IsAlias() || !isStruct(obj.Type()) {
					continue
				}
				wrapper := types.NewPointer(obj.Type())
				if !types.Implements(wrapper, u) {
					continue
				}
				if text := write(wrapper); text != "" {
					h.Wrappers = append(h.Wrappers, text)
				}
				for f := range obj.Type().Underlying().(*types.Struct).Fields() {
					visit(f.Type(), true)
				}
			}
		}
	}
	for _, name := range p.Types.Scope().Names() {
		if f, ok := p.Types.Scope().Lookup(name).(*types.Func); ok && strings.HasPrefix(name, "Rule") {
			for v := range f.Signature().Params().Variables() {
				visit(v.Type(), false)
			}
		}
	}
}

// addEnum lists the constants of an enum. Of two names for one value it takes
// the one that is declared first.
func (h *HeldTypes) addEnum(t *types.Named, write func(types.Type) string) {
	pkg := t.Obj().Pkg()
	if pkg == nil {
		return
	}
	var found []*types.Const
	for _, name := range pkg.Scope().Names() {
		if c, ok := pkg.Scope().Lookup(name).(*types.Const); ok && c.Exported() && types.Identical(c.Type(), t) {
			found = append(found, c)
		}
	}
	slices.SortStableFunc(found, func(a, b *types.Const) int { return cmp.Compare(a.Pos(), b.Pos()) })
	enum := HeldEnum{}
	for _, c := range found {
		x, ok := constant.Int64Val(c.Val())
		if ok && !slices.ContainsFunc(enum.Values, func(v HeldConstant) bool { return v.Value == x }) {
			enum.Values = append(enum.Values, HeldConstant{x, pkg.Path(), pkg.Name(), c.Name()})
		}
	}
	if len(enum.Values) == 0 {
		return
	}
	if enum.Type = write(t); enum.Type != "" {
		h.Enums = append(h.Enums, enum)
	}
}
