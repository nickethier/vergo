package modstate

import (
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/constant"
	"go/format"
	"go/token"
	"go/types"
	"reflect"

	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/structured"
	"golang.org/x/tools/go/packages"
)

// Local recognizes a single selected read-only range before marker erasure.
// Its obligations describe bounds and a direct call on an arbitrary
// element. They never establish slice contents or the complete source
// semantics of the function.
func Local(src mc.Source, target mc.Target) (StateCheck, error) {
	if target.Instance != "" || target.Receiver != "" || target.Name == "_" || target.Name == "init" || src.Width != 32 && src.Width != 64 {
		return StateCheck{}, structured.ErrUnsupported
	}
	for _, p := range src.Packages {
		if p.ForTest != "" || p.PkgPath != target.Package {
			continue
		}
		if p.IllTyped || len(p.Errors) > 0 || p.Types == nil || p.TypesInfo == nil || p.Fset == nil || p.TypesSizes == nil || p.TypesSizes.Sizeof(types.Typ[types.Int])*8 != int64(src.Width) {
			return StateCheck{}, structured.ErrUnsupported
		}
		fn, ok := p.Types.Scope().Lookup(target.Name).(*types.Func)
		marker := p.Imports[mc.MarkerPath]
		if !ok || marker == nil || marker.Types == nil || marker.Types.Path() != mc.MarkerPath {
			return StateCheck{}, structured.ErrUnsupported
		}
		for _, file := range p.Syntax {
			for _, d := range file.Decls {
				fd, ok := d.(*ast.FuncDecl)
				if !ok || p.TypesInfo.Defs[fd.Name] != fn {
					continue
				}
				l := rangeModel{pkg: p, marker: marker.Types, fn: fn, width: src.Width}
				if !l.match(fd) {
					return StateCheck{}, fmt.Errorf("%s: %w", p.Fset.PositionFor(fd.Pos(), false), structured.ErrUnsupported)
				}
				if l.callee != nil {
					if err := l.bindCall(src); err != nil {
						return StateCheck{}, err
					}
				}
				out, err := l.generate(target)
				if err != nil {
					return StateCheck{}, err
				}
				h := sha256.New()
				fmt.Fprintf(h, "local/v%d/%d/%s/%s\n", StateVersion, src.Width, target.Package, target.Name)
				if err := format.Node(h, p.Fset, fd); err != nil {
					return StateCheck{}, err
				}
				if l.callee != nil {
					if err := format.Node(h, p.Fset, l.callee); err != nil {
						return StateCheck{}, err
					}
				}
				for _, r := range out.Required {
					fmt.Fprintf(h, "\n%q %x", r.Origin.Site, r.Claim.ID())
				}
				copy(out.Source[:], h.Sum(nil))
				return out, nil
			}
		}
	}
	return StateCheck{}, structured.ErrUnsupported
}

// ValidateLocal detects stale boundaries or missing occurrences. Successfully
// regenerating the model does not discharge any obligation.
func ValidateLocal(src mc.Source, target mc.Target, check StateCheck) error {
	current, err := Local(src, target)
	if err != nil {
		return err
	}
	if !reflect.DeepEqual(check, current) {
		return fmt.Errorf("range check differs from selected source")
	}
	return nil
}

type rangeModel struct {
	pkg                               *packages.Package
	marker                            *types.Package
	fn                                *types.Func
	width                             uint8
	loop                              *ast.RangeStmt
	xs, index, element                types.Object
	invariant, assertion              bounds
	invariantAt, assertAt, continueAt token.Pos
	callee                            *ast.FuncDecl
	callAt                            token.Pos
	requires                          []mc.Clause
}

type bounds uint8

const (
	nonnegative bounds = 1 << iota
	atMostLength
	belowLength
)

func (l *rangeModel) ref(e ast.Expr, obj types.Object) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && obj != nil && l.pkg.TypesInfo.Uses[id] == obj
}

func literalZero(e ast.Expr) bool {
	x, ok := ast.Unparen(e).(*ast.BasicLit)
	return ok && x.Kind == token.INT && x.Value == "0"
}

func (l *rangeModel) match(fd *ast.FuncDecl) bool {
	sig := l.fn.Signature()
	if fd.Body == nil || len(fd.Body.List) != 1 || sig.Recv() != nil || sig.TypeParams().Len() != 0 || sig.Variadic() || sig.Params().Len() != 1 || sig.Results().Len() != 0 {
		return false
	}
	l.xs = sig.Params().At(0)
	if !types.Identical(l.xs.Type(), types.NewSlice(types.Typ[types.Uint64])) {
		return false
	}
	r, ok := fd.Body.List[0].(*ast.RangeStmt)
	if !ok || r.Tok != token.DEFINE || !l.ref(r.X, l.xs) || len(r.Body.List) == 0 {
		return false
	}
	l.loop = r
	key, ok := r.Key.(*ast.Ident)
	value, vok := r.Value.(*ast.Ident)
	if !ok || !vok || key.Name == "_" || value.Name == "_" {
		return false
	}
	l.index, l.element = l.pkg.TypesInfo.Defs[key], l.pkg.TypesInfo.Defs[value]
	body := r.Body.List
	if !l.guard(body[0]) {
		return false
	}
	body = body[1:]
	if len(body) > 0 {
		if cond, ok := body[0].(*ast.IfStmt); ok {
			eq, ok := cond.Cond.(*ast.BinaryExpr)
			if cond.Init != nil || cond.Else != nil || !ok || eq.Op != token.EQL || !l.ref(eq.X, l.element) || !literalZero(eq.Y) || len(cond.Body.List) != 1 {
				return false
			}
			jump, ok := cond.Body.List[0].(*ast.BranchStmt)
			if !ok || jump.Tok != token.CONTINUE || jump.Label != nil {
				return false
			}
			l.continueAt = jump.Pos()
			body = body[1:]
		}
	}
	// Only the read-only blank assignment may follow the optional edge.
	if len(body) == 0 {
		return true
	}
	a, ok := body[0].(*ast.AssignStmt)
	if len(body) != 1 || !ok || a.Tok != token.ASSIGN || len(a.Lhs) != 1 || len(a.Rhs) != 1 {
		return false
	}
	id, ok := a.Lhs[0].(*ast.Ident)
	if !ok || id.Name != "_" {
		return false
	}
	return l.ref(a.Rhs[0], l.element) || l.identity(a.Rhs[0])
}

func (l *rangeModel) markerRef(e ast.Expr, name string) bool {
	sel, ok := e.(*ast.SelectorExpr)
	return ok && l.ref(sel.Sel, l.marker.Scope().Lookup(name))
}

func (l *rangeModel) guard(stmt ast.Stmt) bool {
	g, ok := stmt.(*ast.IfStmt)
	if !ok || g.Init != nil || g.Else != nil || !l.markerRef(g.Cond, "Spec") || len(g.Body.List) != 3 {
		return false
	}
	info := l.pkg.TypesInfo
	value := info.Types[g.Cond].Value
	if value == nil || value.Kind() != constant.Bool || constant.BoolVal(value) {
		return false
	}
	body := g.Body.List
	d, ok := body[0].(*ast.DeclStmt)
	if !ok {
		return false
	}
	gen, ok := d.Decl.(*ast.GenDecl)
	if !ok || gen.Tok != token.VAR || gen.Lparen.IsValid() || len(gen.Specs) != 1 {
		return false
	}
	v := gen.Specs[0].(*ast.ValueSpec)
	if len(v.Values) != 0 || len(v.Names) != 1 || !l.markerRef(v.Type, "C") {
		return false
	}
	ctx, ok := info.Defs[v.Names[0]].(*types.Var)
	if !ok || l.pkg.TypesSizes.Sizeof(ctx.Type()) != 0 {
		return false
	}
	for i, name := range []string{"Invariant", "Assert"} {
		st, ok := body[i+1].(*ast.ExprStmt)
		if !ok {
			return false
		}
		call, ok := st.X.(*ast.CallExpr)
		if !ok || len(call.Args) != 1 {
			return false
		}
		sel, ok := call.Fun.(*ast.SelectorExpr)
		if !ok || !l.ref(sel.X, ctx) {
			return false
		}
		method, _, _ := types.LookupFieldOrMethod(ctx.Type(), false, l.marker, name)
		fn, ok := method.(*types.Func)
		if !ok || fn.Pkg() != l.marker || !l.ref(sel.Sel, fn) {
			return false
		}
		b := l.bound(call.Args[0])
		if b == 0 {
			return false
		}
		if i == 0 {
			l.invariant, l.invariantAt = b, call.Pos()
		} else {
			l.assertion, l.assertAt = b, call.Pos()
		}
	}
	return true
}

func (l *rangeModel) bound(e ast.Expr) bounds {
	x, ok := ast.Unparen(e).(*ast.BinaryExpr)
	if !ok {
		return 0
	}
	if x.Op == token.LAND {
		left, right := l.simple(x.X), l.simple(x.Y)
		if left == 0 || right == 0 {
			return 0
		}
		return left | right
	}
	return l.simple(x)
}

func (l *rangeModel) simple(e ast.Expr) bounds {
	x, ok := ast.Unparen(e).(*ast.BinaryExpr)
	if !ok {
		return 0
	}
	if x.Op == token.LEQ && literalZero(x.X) && l.ref(x.Y, l.index) || x.Op == token.GEQ && l.ref(x.X, l.index) && literalZero(x.Y) {
		return nonnegative
	}
	call, ok := ast.Unparen(x.Y).(*ast.CallExpr)
	if !l.ref(x.X, l.index) || !ok || !l.ref(call.Fun, types.Universe.Lookup("len")) || len(call.Args) != 1 || !l.ref(call.Args[0], l.xs) {
		return 0
	}
	switch x.Op {
	case token.LEQ:
		return atMostLength
	case token.LSS:
		return belowLength
	}
	return 0
}
