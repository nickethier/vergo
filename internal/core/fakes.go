package core

import (
	"cmp"
	"fmt"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// Fake is an interface in the inputs of a rule for which vergo try can write a
// type. Its methods return random values.
type Fake struct {
	Type    string // Go source, like all types here
	Methods []FakeMethod
}

type FakeMethod struct {
	Name, Params, Results string
	Outs                  []struct{} // one for each result
	Calls                 []int      // the parameters that are functions, which the method calls
}

// standard reports whether the standard library declares t, seen from package path.
func standard(t types.Type, path string) bool {
	named, ok := t.(*types.Named)
	return ok && named.Obj().Pkg() != nil && !ownPath(named.Obj().Pkg().Path(), path)
}

// findFakes lists the interfaces that the rules in p can get.
func (h *HeldTypes) findFakes(p *packages.Package, names map[string]string) {
	seen := map[types.Type]bool{}
	var visit func(t types.Type)
	visit = func(t types.Type) {
		t = types.Unalias(t)
		if seen[t] || len(seen) > 1<<10 {
			return
		}
		seen[t] = true
		switch u := t.Underlying().(type) {
		case *types.Struct:
			for f := range u.Fields() {
				if !libraryField(t, f) {
					visit(f.Type())
				}
			}
		case *types.Pointer:
			visit(u.Elem())
		case *types.Slice:
			visit(u.Elem())
		case *types.Array:
			visit(u.Elem())
		case *types.Map:
			visit(u.Elem())
		case *types.Interface:
			if !isDependency(t) || !u.IsMethodSet() {
				return
			}
			w := sourceWriter{path: p.PkgPath, names: names, imports: map[string]string{}, ok: true}
			fake := Fake{Type: w.write(t)}
			for m := range u.Methods() {
				if !m.Exported() {
					return // Only its own package can have such a type.
				}
				sig := m.Signature()
				if standard(t, p.PkgPath) && slices.ContainsFunc(slices.Collect(sig.Params().Variables()), func(v *types.Var) bool { return cmp.Or(handedOver(v.Type()), sharedPart(v.Type())) != "" }) {
					// The documentation says more about the results, as for io.Reader.
					return
				}
				var calls []int
				for i := range sig.Params().Len() {
					if isFunctionType(sig.Params().At(i).Type()) {
						calls = append(calls, i)
					}
				}
				fake.Methods = append(fake.Methods, FakeMethod{m.Name(), w.list("p", sig.Params(), sig.Variadic()), w.list("r", sig.Results(), false), make([]struct{}, sig.Results().Len()), calls})
			}
			if !w.ok {
				return
			}
			for path, name := range w.imports {
				h.Imports[path] = name
			}
			if !slices.ContainsFunc(h.Fakes, func(f Fake) bool { return f.Type == fake.Type }) {
				h.Fakes = append(h.Fakes, fake)
			}
		}
	}
	for _, name := range p.Types.Scope().Names() {
		if f, ok := p.Types.Scope().Lookup(name).(*types.Func); ok && strings.HasPrefix(name, "Rule") {
			for v := range f.Signature().Params().Variables() {
				visit(v.Type())
			}
		}
	}
}

// sourceWriter writes types for a file in the package path. It clears ok for a
// type that such a file cannot name.
type sourceWriter struct {
	path           string
	names, imports map[string]string
	ok             bool
}

func (w *sourceWriter) write(t types.Type) string {
	var check func(t types.Type, depth int)
	check = func(t types.Type, depth int) {
		if depth > maxIRDepth {
			w.ok = false
			return
		}
		switch t := t.(type) {
		case *types.Named:
			obj := t.Obj()
			if obj.Pkg() != nil && (obj.Parent() != obj.Pkg().Scope() || !obj.Exported() && obj.Pkg().Path() != w.path) {
				w.ok = false
			}
			for a := range t.TypeArgs().Types() {
				check(a, depth+1)
			}
		case *types.Alias:
			obj := t.Obj()
			if obj.Pkg() != nil && (obj.Parent() != obj.Pkg().Scope() || !obj.Exported() && obj.Pkg().Path() != w.path) {
				w.ok = false
			}
		case *types.Pointer:
			check(t.Elem(), depth+1)
		case *types.Slice:
			check(t.Elem(), depth+1)
		case *types.Array:
			check(t.Elem(), depth+1)
		case *types.Chan:
			check(t.Elem(), depth+1)
		case *types.Map:
			check(t.Key(), depth+1)
			check(t.Elem(), depth+1)
		case *types.Signature:
			for v := range t.Params().Variables() {
				check(v.Type(), depth+1)
			}
			for v := range t.Results().Variables() {
				check(v.Type(), depth+1)
			}
		case *types.Struct, *types.TypeParam:
			w.ok = false
		case *types.Interface:
			w.ok = w.ok && t.Empty()
		}
	}
	check(t, 0)
	return types.TypeString(t, func(pkg *types.Package) string {
		path := pkg.Path()
		if path == w.path {
			return ""
		}
		w.ok = w.ok && importable(path, w.path)
		if w.names[path] == "" {
			w.names[path] = fmt.Sprintf("vergo_held%d", len(w.names))
		}
		w.imports[path] = w.names[path]
		return w.names[path]
	})
}

// importable reports whether a file of package from can import path. Only code
// beside an internal directory can import what is in it.
func importable(path, from string) bool {
	parts := strings.Split(path, "/")
	if slices.Contains(parts, "vendor") {
		return false
	}
	for i, part := range slices.Backward(parts) {
		if part == "internal" {
			parent := strings.Join(parts[:i], "/")
			return parent != "" && strings.HasPrefix(strings.TrimSuffix(from, "_test")+"/", parent+"/")
		}
	}
	return true
}

func (w *sourceWriter) list(prefix string, vars *types.Tuple, variadic bool) string {
	parts := make([]string, vars.Len())
	for i := range parts {
		t, dots := vars.At(i).Type(), ""
		if variadic && i == len(parts)-1 {
			t, dots = t.(*types.Slice).Elem(), "..."
		}
		parts[i] = fmt.Sprintf("%s%d %s%s", prefix, i, dots, w.write(t))
	}
	return strings.Join(parts, ", ")
}
