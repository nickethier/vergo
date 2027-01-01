package modcontract

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// Declarations enforces single ownership across both authoring forms.
func Declarations(src Source) (Registry, error) {
	external, err := External(src, LowerPredicate)
	if err != nil {
		return nil, err
	}
	inline, err := Inline(src, LowerPredicate)
	if err != nil {
		return nil, err
	}
	return Collect(append(external, inline...), nil)
}

// Inline checks typed source before SSA drops unreachable blocks. The
// allowlist contains individual marker references, never entire functions:
// a valid first block cannot hide another use elsewhere in the file.
func Inline(src Source, lower PredicateLowerer) ([]Declaration, error) {
	var decls []Declaration
	for pkg := range packages.Postorder(slices.Concat(src.Packages, src.Dependencies)) {
		if pkg.ForTest != "" || pkg.PkgPath == MarkerPath || pkg.Imports[MarkerPath] == nil {
			continue
		}
		if pkg.IllTyped || len(pkg.Errors) > 0 || pkg.TypesInfo == nil {
			return nil, fmt.Errorf("cannot inspect inline markers in invalid package %s", pkg.ID)
		}
		for _, file := range pkg.Syntax {
			if strings.HasSuffix(pkg.Fset.PositionFor(file.Pos(), false).Filename, "_test.go") {
				continue
			}
			allowed := map[*ast.Ident]bool{}
			for _, d := range file.Decls {
				fd, ok := d.(*ast.FuncDecl)
				if !ok || fd.Body == nil || len(fd.Body.List) == 0 {
					continue
				}
				guard, ok := fd.Body.List[0].(*ast.IfStmt)
				if !ok {
					continue
				}
				id := markerReference(pkg.TypesInfo, guard.Cond, "Spec")
				if id == nil {
					continue
				}
				allowed[id] = true
				decl, err := inlineDeclaration(pkg, fd, guard, src.Width, lower, allowed)
				if err != nil {
					return nil, fmt.Errorf("%s: %w", pkg.Fset.PositionFor(guard.Pos(), false), err)
				}
				decls = append(decls, decl)
			}
			for node := range ast.Preorder(file) {
				name, ok := node.(*ast.Ident)
				if !ok || allowed[name] {
					continue
				}
				obj := pkg.TypesInfo.Uses[name]
				if obj != nil && obj.Pkg() != nil && obj.Pkg().Path() == MarkerPath {
					return nil, fmt.Errorf("%s: misplaced contract marker %s", pkg.Fset.PositionFor(name.Pos(), false), name.Name)
				}
			}
		}
	}
	return decls, nil
}

func markerReference(info *types.Info, expr ast.Expr, name string) *ast.Ident {
	var id *ast.Ident
	switch x := ast.Unparen(expr).(type) {
	case *ast.Ident:
		id = x
	case *ast.SelectorExpr:
		id = x.Sel
	default:
		return nil
	}
	obj := info.Uses[id]
	if obj == nil || obj.Name() != name || obj.Pkg() == nil || obj.Pkg().Path() != MarkerPath {
		return nil
	}
	return id
}

func inlineDeclaration(pkg *packages.Package, fd *ast.FuncDecl, guard *ast.IfStmt, width uint8, lower PredicateLowerer, allowed map[*ast.Ident]bool) (Declaration, error) {
	info := pkg.TypesInfo
	value := info.Types[guard.Cond].Value
	if guard.Init != nil || guard.Else != nil || value == nil || value.Kind() != constant.Bool || constant.BoolVal(value) {
		return Declaration{}, fmt.Errorf("expected constant-false contract.Spec without an initializer or else")
	}
	body := guard.Body.List
	ctx, id := inlineContext(info, body)
	if ctx == nil {
		return Declaration{}, fmt.Errorf("expected a leading var declaration of one contract.C")
	}
	allowed[id] = true
	fn := info.Defs[fd.Name].(*types.Func)
	sig := fn.Signature()
	if sig.TypeParams().Len() != 0 || sig.RecvTypeParams().Len() != 0 || fn.Name() == "_" || fn.Name() == "init" && sig.Recv() == nil {
		return Declaration{}, fmt.Errorf("inline contracts require a concrete named target")
	}
	var vars Parameters
	if sig.Recv() != nil {
		vars.Inputs = append(vars.Inputs, sig.Recv())
	}
	for i := 0; i < sig.Params().Len(); i++ {
		vars.Inputs = append(vars.Inputs, sig.Params().At(i))
	}
	for i := 0; i < sig.Results().Len(); i++ {
		v := sig.Results().At(i)
		if v.Name() == "" || v.Name() == "_" {
			return Declaration{}, fmt.Errorf("inline contracts require named results")
		}
		vars.Results = append(vars.Results, v)
	}
	clauses, err := ValidateBody(pkg, body[1:], ctx, vars, width, lower)
	if err != nil {
		return Declaration{}, err
	}
	// ValidateBody has established direct method calls on ctx. Only those
	// selectors may refer to markers, including inside the guard.
	for _, stmt := range body[1:] {
		call := ast.Unparen(stmt.(*ast.ExprStmt).X).(*ast.CallExpr)
		allowed[ast.Unparen(call.Fun).(*ast.SelectorExpr).Sel] = true
	}
	return Declaration{Target: TargetOf(fn, nil), At: pkg.Fset.PositionFor(guard.Pos(), false), Clauses: clauses}, nil
}

func inlineContext(info *types.Info, body []ast.Stmt) (*types.Var, *ast.Ident) {
	if len(body) == 0 {
		return nil, nil
	}
	stmt, ok := body[0].(*ast.DeclStmt)
	if !ok {
		return nil, nil
	}
	decl, ok := stmt.Decl.(*ast.GenDecl)
	if !ok || decl.Tok != token.VAR || len(decl.Specs) != 1 || decl.Lparen.IsValid() {
		return nil, nil
	}
	spec := decl.Specs[0].(*ast.ValueSpec)
	if len(spec.Names) != 1 || len(spec.Values) != 0 || spec.Type == nil {
		return nil, nil
	}
	ctx, _ := info.Defs[spec.Names[0]].(*types.Var)
	id := markerReference(info, spec.Type, "C")
	if id == nil || !markerContext(ctx) {
		return nil, nil
	}
	s, ok := ctx.Type().Underlying().(*types.Struct)
	if !ok || s.NumFields() != 0 {
		return nil, nil
	}
	return ctx, id
}
