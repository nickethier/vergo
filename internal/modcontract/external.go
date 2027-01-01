package modcontract

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

// External resolves declarations in selected test files, even when test
// callers are excluded. A test variant and the ordinary package can contain
// distinct Go objects for the same declaration. Match the physical source,
// never the name alone, and do all type comparisons within the variant.
func External(src Source, lower PredicateLowerer) ([]Declaration, error) {
	type origin struct {
		path string
		at   token.Position
	}
	production := map[origin]bool{}
	seen := map[origin]bool{}
	var decls []Declaration
	owners := map[Target]token.Position{}
	var origins []origin
	for pkg := range packages.Postorder(slices.Concat(src.Packages, src.Dependencies)) {
		if pkg.IllTyped || len(pkg.Errors) > 0 {
			return nil, fmt.Errorf("cannot discover contracts in invalid package %s", pkg.ID)
		}
		for _, file := range pkg.Syntax {
			test := strings.HasSuffix(pkg.Fset.PositionFor(file.Pos(), false).Filename, "_test.go")
			if !test && pkg.ForTest != "" {
				continue
			}
			for _, d := range file.Decls {
				fd, ok := d.(*ast.FuncDecl)
				if !ok {
					continue
				}
				key := origin{pkg.PkgPath, pkg.Fset.PositionFor(fd.Name.Pos(), false)}
				if !test {
					production[key] = true
					continue
				}
				if fd.Recv != nil || !strings.HasPrefix(fd.Name.Name, "Contract") || seen[key] {
					continue
				}
				seen[key] = true
				fn, _ := pkg.TypesInfo.Defs[fd.Name].(*types.Func)
				if fn == nil || fn.Signature().Params().Len() == 0 || !markerContext(fn.Signature().Params().At(0)) {
					continue
				}
				decl, target, err := externalDeclaration(pkg, fd, fn, src.Width, lower)
				if err != nil {
					return nil, fmt.Errorf("%s: %w", key.at, err)
				}
				if prev, ok := owners[decl.Target]; ok {
					return nil, fmt.Errorf("duplicate contract for %v at %s and %s", decl.Target, prev, decl.At)
				}
				owners[decl.Target] = decl.At
				decls = append(decls, decl)
				origins = append(origins, origin{decl.Target.Package, pkg.Fset.PositionFor(target.Origin().Pos(), false)})
			}
		}
	}
	for i, key := range origins {
		if !production[key] {
			return nil, fmt.Errorf("%s: target %v is not a production declaration in the selected build", decls[i].At, decls[i].Target)
		}
	}
	return decls, nil
}

func markerContext(ctx *types.Var) bool {
	if ctx == nil {
		return false
	}
	n, ok := types.Unalias(ctx.Type()).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == MarkerPath && n.Obj().Name() == "C"
}

func externalDeclaration(pkg *packages.Package, fd *ast.FuncDecl, fn *types.Func, width uint8, lower PredicateLowerer) (Declaration, *types.Func, error) {
	if fd.Body == nil {
		return Declaration{}, nil, fmt.Errorf("missing contract body")
	}
	params := fn.Signature().Params()
	ctx := params.At(0)
	body := fd.Body.List
	b := Binding{Declaration: fn, Context: ctx.Type()}
	var args []types.Type
	if len(body) > 0 {
		if name, arg := markerCall(pkg.TypesInfo, body[0], ctx); name == "For" {
			b.Explicit, args = explicitFunction(pkg.TypesInfo, arg)
			if b.Explicit == nil {
				return Declaration{}, nil, fmt.Errorf("c.For requires a declared function or direct method expression")
			}
			body = body[1:]
		}
	}
	target, err := Resolve(b)
	if err != nil {
		return Declaration{}, nil, err
	}
	sig := target.Signature()
	if sig.TypeParams().Len() != 0 {
		return Declaration{}, nil, fmt.Errorf("target must supply concrete type arguments")
	}
	var vars Parameters
	for i := 1; i < params.Len(); i++ {
		if i < params.Len()-sig.Results().Len() {
			vars.Inputs = append(vars.Inputs, params.At(i))
		} else {
			vars.Results = append(vars.Results, params.At(i))
		}
	}
	clauses, err := ValidateBody(pkg, body, ctx, vars, width, lower)
	if err != nil {
		return Declaration{}, nil, err
	}
	return Declaration{Target: TargetOf(target, args), At: pkg.Fset.PositionFor(fd.Name.Pos(), false), Clauses: clauses}, target, nil
}

// explicitFunction never guesses a function from a variable or bound value.
// A promoted method or adjusted receiver would introduce an extra operation.
func explicitFunction(info *types.Info, expr ast.Expr) (*types.Func, []types.Type) {
	expr = ast.Unparen(expr)
	switch x := expr.(type) {
	case *ast.IndexExpr:
		expr = ast.Unparen(x.X)
	case *ast.IndexListExpr:
		expr = ast.Unparen(x.X)
	}
	var id *ast.Ident
	switch x := expr.(type) {
	case *ast.Ident:
		id = x
	case *ast.SelectorExpr:
		if sel := info.Selections[x]; sel != nil {
			f, ok := sel.Obj().(*types.Func)
			if !ok || sel.Kind() != types.MethodExpr || len(sel.Index()) != 1 || types.IsInterface(sel.Recv()) || !types.Identical(sel.Recv(), f.Signature().Recv().Type()) {
				return nil, nil
			}
			return f, nil
		}
		id = x.Sel
	default:
		return nil, nil
	}
	f, ok := info.Uses[id].(*types.Func)
	if !ok || f.Pkg() == nil {
		return nil, nil
	}
	instance, ok := info.Instances[id]
	if !ok {
		return f, nil
	}
	var args []types.Type
	for i := 0; i < instance.TypeArgs.Len(); i++ {
		args = append(args, types.Unalias(instance.TypeArgs.At(i)))
	}
	return types.NewFunc(f.Pos(), f.Pkg(), f.Name(), instance.Type.(*types.Signature)), args
}

// markerCall accepts only calls on the exact context object. In particular,
// method values, receiver aliases and calls on a shadowed name cannot match.
func markerCall(info *types.Info, stmt ast.Stmt, ctx *types.Var) (string, ast.Expr) {
	s, ok := stmt.(*ast.ExprStmt)
	if !ok {
		return "", nil
	}
	call, ok := ast.Unparen(s.X).(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return "", nil
	}
	sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return "", nil
	}
	id, ok := ast.Unparen(sel.X).(*ast.Ident)
	if !ok || info.Uses[id] != ctx {
		return "", nil
	}
	method := info.Selections[sel]
	if method == nil || method.Kind() != types.MethodVal || method.Obj().Pkg().Path() != MarkerPath {
		return "", nil
	}
	return method.Obj().Name(), call.Args[0]
}

// ValidateBody validates the common clause list after any external target
// selector. The lowerer checks the expression grammar and parameter scope.
func ValidateBody(pkg *packages.Package, body []ast.Stmt, ctx *types.Var, vars Parameters, width uint8, lower PredicateLowerer) ([]Clause, error) {
	if !markerContext(ctx) || lower == nil || len(body) == 0 {
		return nil, fmt.Errorf("expected a contract context, predicate lowerer and at least one clause")
	}
	var clauses []Clause
	count := map[ClauseKind]int{}
	for _, stmt := range body {
		at := pkg.Fset.PositionFor(stmt.Pos(), false)
		name, arg := markerCall(pkg.TypesInfo, stmt, ctx)
		var kind ClauseKind
		switch name {
		case "Requires":
			kind = Requires
		case "Ensures":
			kind = Ensures
		default:
			return nil, fmt.Errorf("%s: expected a direct Requires or Ensures call on the contract context", at)
		}
		c, err := lower(pkg, arg, vars, kind, width)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", at, err)
		}
		count[kind]++
		c.At, c.Kind, c.Label = at, kind, fmt.Sprintf("%s.%d", kind, count[kind])
		clauses = append(clauses, c)
	}
	return clauses, nil
}
