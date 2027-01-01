package modcontract

import (
	"go/ast"
	"go/token"
	"slices"

	"golang.org/x/tools/go/packages"
)

// Prepare validates both forms before consuming a private typed build.
// x/tools may retain even a constant-false branch. Remove only the exact
// reviewed leading guard. Keep every production position and binding.
func Prepare(src Source) (Registry, error) {
	reg, err := Declarations(src)
	if err != nil {
		return nil, err
	}
	sites := map[token.Position]bool{}
	for _, d := range reg {
		sites[d.At] = true
	}
	for p := range packages.Postorder(slices.Concat(src.Packages, src.Dependencies)) {
		if p.Imports[MarkerPath] == nil {
			continue
		}
		for _, file := range p.Syntax {
			for _, d := range file.Decls {
				fn, ok := d.(*ast.FuncDecl)
				if !ok || fn.Body == nil || len(fn.Body.List) == 0 {
					continue
				}
				guard, ok := fn.Body.List[0].(*ast.IfStmt)
				if !ok || !sites[p.Fset.PositionFor(guard.Pos(), false)] || markerReference(p.TypesInfo, guard.Cond, "Spec") == nil {
					continue
				}
				fn.Body.List = fn.Body.List[1:]
			}
		}
	}
	return reg, nil
}
