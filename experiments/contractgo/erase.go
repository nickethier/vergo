package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
)

// Range bindings referenced exclusively inside a contract would cause an
// unused-variable error after erasure. Blank them in the compiler input.
// Consult object identities, including in nested loops, rather than spelling.
func eraseRangeBindings(src []byte) {
	set := token.NewFileSet()
	f, err := parser.ParseFile(set, "plain.go", src, 0)
	check(err)
	ti := types.Info{Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}}
	cfg := types.Config{Error: func(error) {}}
	// Ignore unused diagnostics here. cmd/compile validates the final program.
	_, _ = cfg.Check("lab", set, []*ast.File{f}, &ti)
	used := map[types.Object]bool{}
	for _, obj := range ti.Uses {
		used[obj] = true
	}
	blank := func(start, end token.Pos) {
		for i := set.PositionFor(start, false).Offset; i < set.PositionFor(end, false).Offset; i++ {
			if src[i] != '\n' {
				src[i] = ' '
			}
		}
	}
	ast.Inspect(f, func(n ast.Node) bool {
		x, ok := n.(*ast.RangeStmt)
		if !ok || x.Tok != token.DEFINE {
			return true
		}
		remaining := false
		for _, e := range []ast.Expr{x.Key, x.Value} {
			id, ok := e.(*ast.Ident)
			if !ok || id.Name == "_" {
				continue
			}
			if ti.Defs[id] == nil || used[ti.Defs[id]] {
				remaining = true
				continue
			}
			blank(id.Pos(), id.End())
			src[set.PositionFor(id.Pos(), false).Offset] = '_'
		}
		if !remaining {
			blank(x.Key.Pos(), x.TokPos+2)
		}
		return true
	})
}
