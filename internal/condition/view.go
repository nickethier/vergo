package condition

import (
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/format"
	"go/token"
	"go/types"
	"path/filepath"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
	"golang.org/x/tools/go/packages"
)

// viewSafety handles one access on an unmodified entry parameter. A slice
// projects to length and capacity, a pointer to its nil bit. Neither model
// carries contents or claims that a loaded value has any particular value.
func (p *SafetyPlan) viewSafety(pkg *packages.Package, fd *ast.FuncDecl, width uint8) (bool, error) {
	fn := pkg.TypesInfo.Defs[fd.Name].(*types.Func)
	sig := fn.Signature()
	args := sig.Params()
	if args.Len() == 0 {
		return false, nil
	}
	first := args.At(0)
	word := types.Typ[types.Uint64]
	slice := types.NewSlice(word)
	pointer := types.Identical(first.Type(), types.NewPointer(word))
	if !pointer && !types.Identical(first.Type(), slice) {
		return false, nil
	}
	unsupported := fmt.Errorf("unsupported view safety signature or body")
	if sig.Recv() != nil || sig.TypeParams().Len() != 0 || sig.Variadic() || sig.Results().Len() != 1 || fd.Body == nil || args.Len() > 3 || fn.Name() == "_" {
		return true, unsupported
	}
	for i := 1; i < args.Len(); i++ {
		if !types.Identical(args.At(i).Type(), word) {
			return true, unsupported
		}
	}
	body := fd.Body.List
	guarded := len(body) == 2
	if guarded {
		if pointer || args.Len() != 1 || !emptyReturn(pkg.TypesInfo, body[0], first) {
			return true, unsupported
		}
		body = body[1:]
	}
	expr := viewReturn(body)
	var result types.Type = word
	if _, ok := expr.(*ast.SliceExpr); ok {
		result = slice
	}
	if !types.Identical(sig.Results().At(0).Type(), result) {
		return true, unsupported
	}
	location := func(pos token.Pos, origin string) core.Location {
		at := pkg.Fset.PositionFor(pos, false)
		return core.Location{File: filepath.Base(at.Filename), Line: at.Line, Column: at.Column, Origin: origin}
	}
	t := mc.TargetOf(fn, nil)
	site := SafetySite{Owner: t, Path: "entry.check0"}
	source := Source{Program: t.Package + "." + t.Name, Signature: sig.String(), Location: location(fd.Name.Pos(), "function")}
	var callee *ast.FuncDecl
	b := builder{spec: logic.Spec{Width: width}}
	arg := func(label string, sort logic.Sort) uint32 {
		i := len(b.spec.Inputs)
		b.spec.Inputs = append(b.spec.Inputs, sort)
		site.Inputs = append(site.Inputs, label)
		return b.add(logic.Node{Op: logic.Arg, Sort: sort, Value: uint64(i)})
	}
	boolean := func(op logic.Op, nodes ...uint32) uint32 {
		return b.add(logic.Node{Op: op, Sort: logic.Bool, Args: nodes})
	}
	if pointer {
		x, ok := expr.(*ast.StarExpr)
		if !ok || args.Len() != 1 || !viewRef(pkg.TypesInfo, x.X, first) {
			return true, unsupported
		}
		site.Operation, site.At = "deref", location(x.Star, "instruction")
		b.spec.Conclusion = boolean(logic.Not, arg(first.Name()+" == nil", logic.Bool))
	} else {
		length := arg("len("+first.Name()+")", logic.BV64)
		capacity := arg("cap("+first.Name()+")", logic.BV64)
		maxInt := b.add(logic.Node{Op: logic.Const, Sort: logic.BV64, Value: 1<<(width-1) - 1})
		b.spec.Assumptions = []uint32{boolean(logic.Le, length, capacity), boolean(logic.Le, capacity, maxInt)}
		site.Admissible = len(b.spec.Assumptions)
		zero := b.add(logic.Node{Op: logic.Const, Sort: logic.BV64})
		if guarded {
			site.Path = "entry.no.check0"
			b.spec.Assumptions = append(b.spec.Assumptions, boolean(logic.Not, boolean(logic.Eq, length, zero)))
		}
		switch x := expr.(type) {
		case *ast.IndexExpr:
			if !viewRef(pkg.TypesInfo, x.X, first) {
				return true, unsupported
			}
			index := zero
			if args.Len() == 2 && viewRef(pkg.TypesInfo, x.Index, args.At(1)) {
				index = arg(args.At(1).Name(), logic.BV64)
			} else if args.Len() != 1 || !viewZero(x.Index) {
				return true, unsupported
			}
			site.Operation, site.At = "index", location(x.Lbrack, "instruction")
			b.spec.Conclusion = boolean(logic.Lt, index, length)
		case *ast.SliceExpr:
			if args.Len() != 3 || x.Slice3 || !viewRef(pkg.TypesInfo, x.X, first) || !viewRef(pkg.TypesInfo, x.Low, args.At(1)) || !viewRef(pkg.TypesInfo, x.High, args.At(2)) {
				return true, unsupported
			}
			lo, hi := arg(args.At(1).Name(), logic.BV64), arg(args.At(2).Name(), logic.BV64)
			site.Operation, site.At = "slice", location(x.Lbrack, "instruction")
			// For a two-index slice the upper bound may exceed len.
			no := b.add(logic.Node{Op: logic.Const, Sort: logic.Bool})
			b.spec.Conclusion = boolean(logic.Ite, boolean(logic.Le, lo, hi), boolean(logic.Le, hi, capacity), no)
		case *ast.CallExpr:
			if !guarded || len(x.Args) != 1 || !viewRef(pkg.TypesInfo, x.Args[0], first) {
				return true, unsupported
			}
			callee = firstAccess(pkg, x.Fun)
			if callee == nil {
				return true, unsupported
			}
			site.Operation, site.At = "index", location(x.Lparen, "instruction")
			site.Path += "." + callee.Name.Name + ".entry.check0"
			b.spec.Conclusion = boolean(logic.Lt, zero, length)
		default:
			return true, unsupported
		}
	}
	goal, err := logic.New(b.spec)
	if err != nil {
		return true, err
	}
	site.Goal = goal
	hash := sha256.New()
	fmt.Fprintf(hash, "view-v1/%d/", width)
	for _, body := range []*ast.FuncDecl{fd, callee} {
		if body != nil {
			if err := format.Node(hash, pkg.Fset, body); err != nil {
				return true, err
			}
		}
	}
	copy(source.IR[:], hash.Sum(nil))
	p.Sources = append(p.Sources, source)
	p.Sites = append(p.Sites, site)
	return true, nil
}

func viewRef(info *types.Info, e ast.Expr, obj types.Object) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && info.Uses[id] == obj
}

func viewReturn(stmts []ast.Stmt) ast.Expr {
	if len(stmts) == 1 {
		if r, ok := stmts[0].(*ast.ReturnStmt); ok && len(r.Results) == 1 {
			return ast.Unparen(r.Results[0])
		}
	}
	return nil
}

func viewZero(e ast.Expr) bool {
	lit, ok := ast.Unparen(e).(*ast.BasicLit)
	return ok && lit.Kind == token.INT && lit.Value == "0"
}

func emptyReturn(info *types.Info, s ast.Stmt, xs *types.Var) bool {
	guard, ok := s.(*ast.IfStmt)
	if !ok || guard.Init != nil || guard.Else != nil || !viewZero(viewReturn(guard.Body.List)) {
		return false
	}
	eq, ok := ast.Unparen(guard.Cond).(*ast.BinaryExpr)
	if !ok || eq.Op != token.EQL || !viewZero(eq.Y) {
		return false
	}
	call, ok := ast.Unparen(eq.X).(*ast.CallExpr)
	return ok && viewRef(info, call.Fun, types.Universe.Lookup("len")) && len(call.Args) == 1 && viewRef(info, call.Args[0], xs)
}

// Recognize the actual local function body, never a callee spelling.
func firstAccess(pkg *packages.Package, e ast.Expr) *ast.FuncDecl {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		return nil
	}
	fn, ok := pkg.TypesInfo.Uses[id].(*types.Func)
	if !ok || fn.Pkg() != pkg.Types {
		return nil
	}
	sig := fn.Signature()
	if sig.Recv() != nil || sig.TypeParams().Len() != 0 || sig.Variadic() || sig.Params().Len() != 1 || !types.Identical(sig.Params().At(0).Type(), types.NewSlice(types.Typ[types.Uint64])) {
		return nil
	}
	for _, f := range pkg.Syntax {
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || pkg.TypesInfo.Defs[fd.Name] != fn || fd.Body == nil {
				continue
			}
			x, ok := viewReturn(fd.Body.List).(*ast.IndexExpr)
			if ok && viewRef(pkg.TypesInfo, x.X, sig.Params().At(0)) && viewZero(x.Index) {
				return fd
			}
			return nil
		}
	}
	return nil
}
