package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
)

// A deliberately narrow typed AST recognizer. No general points-to claim.
func classify(f *ast.FuncDecl, info *types.Info) string {
	sig := info.Defs[f.Name].Type().(*types.Signature)
	u64slice := types.NewSlice(types.Typ[types.Uint64])
	if f.Recv != nil || sig.TypeParams().Len() != 0 || sig.Variadic() || sig.Params().Len() != 1 || sig.Results().Len() != 1 || !types.Identical(sig.Params().At(0).Type(), u64slice) || !types.Identical(sig.Results().At(0).Type(), u64slice) || f.Body == nil {
		return "outside-shape"
	}
	use := func(e ast.Expr, o types.Object) bool {
		id, ok := e.(*ast.Ident)
		return ok && o != nil && info.Uses[id] == o
	}
	binding := func(e ast.Expr) types.Object {
		id, ok := e.(*ast.Ident)
		if !ok {
			return nil
		}
		return info.Defs[id]
	}
	input := sig.Params().At(0)
	s := f.Body.List
	if len(s) == 0 {
		return "empty"
	}
	decl, ok := s[0].(*ast.AssignStmt)
	if !ok || decl.Tok != token.DEFINE || len(decl.Lhs) != 1 || len(decl.Rhs) != 1 {
		return "unknown-binding"
	}
	out := binding(decl.Lhs[0])
	alloc, ok := decl.Rhs[0].(*ast.CallExpr)
	if !ok || !use(alloc.Fun, types.Universe.Lookup("make")) || len(alloc.Args) != 2 || out == nil || !types.Identical(out.Type(), u64slice) {
		return "no-fresh-allocation"
	}
	length, ok := alloc.Args[1].(*ast.CallExpr)
	if !ok || !use(length.Fun, types.Universe.Lookup("len")) || len(length.Args) != 1 || !use(length.Args[0], input) {
		return "unknown-extent"
	}
	if len(s) != 3 {
		return "extra-effect-or-escape"
	}
	loop, ok := s[1].(*ast.RangeStmt)
	if !ok || loop.Tok != token.DEFINE || !use(loop.X, input) || len(loop.Body.List) != 1 {
		return "unknown-loop"
	}
	store, ok := loop.Body.List[0].(*ast.AssignStmt)
	if !ok || store.Tok != token.ASSIGN || len(store.Lhs) != 1 || len(store.Rhs) != 1 {
		return "unknown-update"
	}
	dest, ok := store.Lhs[0].(*ast.IndexExpr)
	if !ok || !use(dest.X, out) || !use(dest.Index, binding(loop.Key)) {
		return "unknown-destination"
	}
	mul, ok := store.Rhs[0].(*ast.BinaryExpr)
	if !ok || mul.Op != token.MUL || !use(mul.X, binding(loop.Value)) {
		return "unknown-transform"
	}
	factor, ok := mul.Y.(*ast.BasicLit)
	if !ok || factor.Kind != token.INT || factor.Value != "2" {
		return "unknown-factor"
	}
	ret, ok := s[2].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 || !use(ret.Results[0], out) {
		return "unknown-return"
	}
	return "lift-fresh-local"
}

func guards(file string, expected map[string]string) {
	fs := token.NewFileSet()
	f, err := parser.ParseFile(fs, file, nil, 0)
	if err != nil {
		panic(err)
	}
	info := &types.Info{Defs: make(map[*ast.Ident]types.Object), Uses: make(map[*ast.Ident]types.Object)}
	if _, err := new(types.Config).Check("fixture", fs, []*ast.File{f}, info); err != nil {
		panic(err)
	}
	for _, d := range f.Decls {
		if fn, ok := d.(*ast.FuncDecl); ok {
			name := fn.Name.Name
			if want, selected := expected[name]; selected {
				got := classify(fn, info)
				fmt.Println("guard", name, got)
				if got != want {
					panic("classification mismatch")
				}
				delete(expected, name)
			}
		}
	}
	if len(expected) > 0 {
		panic("missing candidate")
	}
}
