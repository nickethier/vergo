package core

import (
	"go/ast"
	"go/token"
	"go/types"
)

// changedBy returns the path of a package that may change variable v of another
// package, or "". It knows the packages of the program that Vergo loaded: the
// checked ones and all that they import.
func (t *sourceTable) changedBy(v types.Object) string {
	if v == nil || v.Pkg() == nil {
		return ""
	}
	return t.changedName(variableName(v))
}

func (t *sourceTable) changedName(name string) string {
	if t == nil {
		return ""
	}
	if t.changed == nil {
		t.changed = map[string]string{}
		for p, src := range t.packages {
			if src.temporary {
				continue // The copy of a package that is here too.
			}
			for name := range foreignWrites(p, src) {
				if by, ok := t.changed[name]; !ok || p.Path() < by {
					t.changed[name] = p.Path()
				}
			}
		}
	}
	return t.changed[name]
}

// elementsName stands for the elements of slices from a function or a field.
func elementsName(from types.Object) string { return variableName(from) + "[]" }

// calledFunction returns the function that c names, or nil.
func calledFunction(info *types.Info, c *ast.CallExpr) types.Object {
	switch f := ast.Unparen(c.Fun).(type) {
	case *ast.Ident:
		return info.Uses[f]
	case *ast.SelectorExpr:
		return info.Uses[f.Sel]
	}
	return nil
}

func variableName(v types.Object) string { return v.Pkg().Path() + "." + v.Name() }

// foreignWrites names the variables of other packages that code of p assigns, or
// whose address it takes. A change through a copy of a slice or map goes unseen.
// It also names the functions and fields of other packages if p writes elements of
// the slice that it gets there, as in pkg.Name()[0] = 1.
func foreignWrites(p *types.Package, src *packageSource) map[string]bool {
	out := map[string]bool{}
	mark := func(e ast.Expr) {
		inside := false
		for e != nil {
			var id *ast.Ident
			switch x := e.(type) {
			case *ast.ParenExpr:
				e = x.X
				continue
			case *ast.IndexExpr:
				e, inside = x.X, true
				continue
			case *ast.SliceExpr:
				e, inside = x.X, true
				continue
			case *ast.StarExpr:
				e = x.X
				continue
			case *ast.CallExpr:
				if f, ok := calledFunction(src.info, x).(*types.Func); ok && f.Pkg() != nil && f.Pkg().Path() != p.Path() {
					out[elementsName(f)] = true
				}
				return
			case *ast.SelectorExpr:
				if s := src.info.Selections[x]; s != nil {
					if f := s.Obj(); inside && s.Kind() == types.FieldVal && f.Pkg() != nil && f.Pkg().Path() != p.Path() {
						out[elementsName(f)] = true
					}
					inside = false
					e = x.X
					continue
				}
				id = x.Sel
			case *ast.Ident:
				id = x
			default:
				return
			}
			if v, ok := src.info.Uses[id].(*types.Var); ok && v.Pkg() != nil && v.Pkg().Path() != p.Path() && v.Parent() == v.Pkg().Scope() {
				out[variableName(v)] = true
			}
			return
		}
	}
	visit := func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			if x.Tok != token.DEFINE {
				for _, e := range x.Lhs {
					mark(e)
				}
			}
		case *ast.IncDecStmt:
			mark(x.X)
		case *ast.RangeStmt:
			if x.Tok == token.ASSIGN {
				mark(x.Key)
				mark(x.Value)
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				mark(x.X)
			}
		case *ast.SliceExpr:
			if t := src.info.TypeOf(x.X); t != nil {
				if _, ok := t.Underlying().(*types.Array); ok {
					mark(x.X)
				}
			}
		case *ast.SelectorExpr:
			// A method with a pointer receiver gets the address of the variable.
			sel := src.info.Selections[x]
			if sel == nil || sel.Kind() != types.MethodVal || isPointerType(sel.Recv()) {
				break
			}
			if f, ok := sel.Obj().(*types.Func); ok && f.Signature().Recv() != nil && isPointerType(f.Signature().Recv().Type()) {
				mark(x.X)
			}
		case *ast.CallExpr:
			id, ok := ast.Unparen(x.Fun).(*ast.Ident)
			if !ok || len(x.Args) == 0 {
				break
			}
			if b, ok := src.info.Uses[id].(*types.Builtin); ok && (b.Name() == "copy" || b.Name() == "clear" || b.Name() == "delete") {
				mark(&ast.IndexExpr{X: x.Args[0]})
			}
		}
		return true
	}
	for _, file := range src.syntax {
		ast.Inspect(file, visit)
	}
	return out
}
