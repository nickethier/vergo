package modcontract

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
	"golang.org/x/tools/go/types/typeutil"
)

// DiscoverCalls inventories the selected roots, independently of whether
// their bodies can be lowered. Dependencies supply types but aren't caller
// roots. Boundaries describe exported targets whose outside callers are
// explicitly out of scope. Any Gap prevents a complete coverage claim.
func DiscoverCalls(src Source, targets []Target) (Inventory, error) {
	scope := src.Scope
	scope.Patterns = slices.Clone(scope.Patterns)
	scope.Tags = slices.Clone(scope.Tags)
	out := Inventory{Scope: scope}
	wanted := map[Target]bool{}
	for _, t := range targets {
		if t.Package == "" || t.Name == "" || wanted[t] {
			return Inventory{}, fmt.Errorf("invalid or duplicate call target %v", t)
		}
		wanted[t] = true
		if token.IsExported(t.Name) {
			out.Boundaries = append(out.Boundaries, t)
		}
	}
	var roots []*packages.Package
	for _, p := range src.Packages {
		if p == nil || p.Fset == nil || p.TypesInfo == nil || p.Types == nil || p.IllTyped || len(p.Errors) > 0 || len(p.Syntax) == 0 {
			return Inventory{}, fmt.Errorf("missing typed caller source for %v", p)
		}
		if p.ForTest != "" && !scope.Tests || p.Name == "main" && strings.HasSuffix(p.PkgPath, ".test") {
			continue
		}
		roots = append(roots, p)
	}
	if len(roots) == 0 {
		return Inventory{}, fmt.Errorf("no selected caller packages")
	}
	prog, pkgs := ssautil.Packages(roots, ssa.InstantiateGenerics)
	prog.Build()
	calls := ssaCalls(roots, pkgs)
	seen := map[string]bool{}
	for _, p := range roots {
		for _, file := range p.Syntax {
			name := p.Fset.PositionFor(file.Pos(), false).Filename
			if !scope.Tests && strings.HasSuffix(name, "_test.go") {
				continue
			}
			// A test variant also contains the ordinary production files.
			key := p.PkgPath + "\x00" + name
			if seen[key] {
				continue
			}
			seen[key] = true
			out.escapes(p, file, wanted)
			for _, d := range file.Decls {
				caller := Target{Package: p.PkgPath, Name: "init"}
				if fn, ok := d.(*ast.FuncDecl); ok {
					caller = TargetOf(p.TypesInfo.Defs[fn.Name].(*types.Func), nil)
					if fn.Body == nil {
						out.Gaps = append(out.Gaps, Gap{p.Fset.PositionFor(fn.Pos(), false), "missing caller body"})
					}
				}
				ordinal := 0
				ast.PreorderStack(d, nil, func(n ast.Node, stack []ast.Node) bool {
					c, ok := n.(*ast.CallExpr)
					if !ok || p.TypesInfo.Types[c.Fun].IsType() {
						return true
					}
					if _, builtin := typeutil.Callee(p.TypesInfo, c).(*types.Builtin); builtin {
						return true
					}
					site := Site{Caller: caller, At: p.Fset.PositionFor(c.Lparen, false), Ordinal: ordinal}
					ordinal++
					out.observe(p, c, stack, site, calls[callPosition{p.Types, c.Lparen}], wanted)
					return true
				})
			}
		}
	}
	return out, nil
}

// escapes reports each use of a target as a value. Code outside the selection
// can call that value, and no source call in the selection shows it. Matching
// by package and name alone may report too much, never too little.
func (out *Inventory) escapes(p *packages.Package, file *ast.File, wanted map[Target]bool) {
	called := map[*ast.Ident]bool{}
	for n := range ast.Preorder(file) {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			continue
		}
		if id := calleeIdent(c.Fun); id != nil {
			called[id] = true
			// c.For(target) names a target without calling it.
			if f, ok := p.TypesInfo.Uses[id].(*types.Func); ok && f.Pkg() != nil && f.Pkg().Path() == MarkerPath && f.Name() == "For" && len(c.Args) == 1 {
				called[calleeIdent(c.Args[0])] = true
			}
		}
	}
	for n := range ast.Preorder(file) {
		id, ok := n.(*ast.Ident)
		if !ok || called[id] {
			continue
		}
		f, ok := p.TypesInfo.Uses[id].(*types.Func)
		if !ok || f.Pkg() == nil {
			continue
		}
		for t := range wanted {
			if t.Package == f.Pkg().Path() && t.Name == f.Name() {
				out.Gaps = append(out.Gaps, Gap{p.Fset.PositionFor(id.Pos(), false), "target used as a value"})
				break
			}
		}
	}
}

// calleeIdent finds the name of a direct or explicitly instantiated callee.
func calleeIdent(e ast.Expr) *ast.Ident {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		return x
	case *ast.SelectorExpr:
		return x.Sel
	case *ast.IndexExpr:
		return calleeIdent(x.X)
	case *ast.IndexListExpr:
		return calleeIdent(x.X)
	}
	return nil
}

// Test variants may share syntax and token positions while having distinct SSA.
type callPosition struct {
	pkg *types.Package
	pos token.Pos
}

// Include methods even when they are private and never called. Follow
// instantiated function operands to retain concrete copies of generic bodies.
func ssaCalls(roots []*packages.Package, pkgs []*ssa.Package) map[callPosition][]ssa.CallInstruction {
	calls := map[callPosition][]ssa.CallInstruction{}
	seen := map[*ssa.Function]bool{}
	var visit func(*ssa.Function)
	visit = func(fn *ssa.Function) {
		if fn == nil || seen[fn] {
			return
		}
		seen[fn] = true
		for _, child := range fn.AnonFuncs {
			visit(child)
		}
		pkg := fn.Pkg
		if pkg == nil && fn.Origin() != nil {
			pkg = fn.Origin().Pkg
		}
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				if ci, ok := ins.(ssa.CallInstruction); ok && pkg != nil {
					pos := callPosition{pkg.Pkg, ci.Common().Pos()}
					calls[pos] = append(calls[pos], ci)
				}
				var buf [8]*ssa.Value
				for _, op := range ins.Operands(buf[:0]) {
					if f, ok := (*op).(*ssa.Function); ok && len(f.TypeArgs()) != 0 {
						visit(f)
					}
				}
			}
		}
	}
	for i, p := range roots {
		visit(pkgs[i].Func("init"))
		for _, file := range p.Syntax {
			for _, d := range file.Decls {
				if fn, ok := d.(*ast.FuncDecl); ok {
					visit(pkgs[i].Prog.FuncValue(p.TypesInfo.Defs[fn.Name].(*types.Func)))
				}
			}
		}
	}
	return calls
}

func ssaTarget(fn *ssa.Function) Target {
	if fn == nil {
		return Target{}
	}
	obj, ok := fn.Object().(*types.Func)
	if !ok {
		return Target{}
	}
	args := slices.Clone(fn.TypeArgs())
	// Receiver instantiations are already part of Target.Receiver.
	if n := obj.Origin().Signature().RecvTypeParams().Len(); n <= len(args) {
		args = args[n:]
	}
	for i, t := range args {
		args[i] = types.Unalias(t)
	}
	return TargetOf(obj, args)
}

func (out *Inventory) observe(p *packages.Package, c *ast.CallExpr, stack []ast.Node, site Site, calls []ssa.CallInstruction, wanted map[Target]bool) {
	gap := func(reason string) { out.Gaps = append(out.Gaps, Gap{site.At, reason}) }
	direct := typeutil.StaticCallee(p.TypesInfo, c)
	if direct == nil {
		// Even if SSA happens to resolve an alias, don't generalize that to
		// coverage of other values that could escape the selection.
		gap("indirect call or unresolved dispatch")
	}
	possible := func() bool {
		if direct == nil {
			return false
		}
		for t := range wanted {
			if t.Package == direct.Pkg().Path() && t.Name == direct.Name() {
				return true
			}
		}
		return false
	}
	if len(calls) == 0 && possible() {
		gap("source call missing from SSA")
	}
	for _, ci := range calls {
		callee := ssaTarget(ci.Common().StaticCallee())
		if direct != nil && (callee.Package != direct.Pkg().Path() || callee.Name != direct.Name()) {
			gap("source/SSA target mismatch")
			continue
		}
		if ci.Parent().TypeParams().Len() != 0 && len(ci.Parent().TypeArgs()) == 0 && possible() {
			// Its type arguments might match a contracted instantiation
			// even when this open body has no concrete SSA target.
			gap("open generic caller")
		}
		if !wanted[callee] {
			continue
		}
		s := site
		s.Callee = callee
		if owner := ssaTarget(ci.Parent()); owner.Name != "" {
			s.Caller = owner
		} else {
			gap("call in initializer or closure")
		}
		if _, ok := ci.(*ssa.Call); !ok {
			gap("deferred or concurrent call")
		}
		var supported bool
		s.Path, supported = sourcePath(p.TypesInfo, append(stack, c))
		if !supported {
			gap("unsupported control flow")
		}
		out.Sites = append(out.Sites, s)
	}
}

// sourcePath is a diagnostic string, never a proof premise. The proof
// generator must reconstruct reachability after argument evaluation from
// ordered checks. Include fallthrough from simple early returns.
func sourcePath(info *types.Info, stack []ast.Node) (string, bool) {
	var guards []string
	supported := true
	for i, n := range stack {
		if i+1 == len(stack) {
			break
		}
		child := stack[i+1]
		switch n := n.(type) {
		case *ast.BlockStmt:
			for _, stmt := range n.List {
				if stmt == child {
					break
				}
				if prev, ok := stmt.(*ast.IfStmt); ok && prev.Else == nil && len(prev.Body.List) > 0 {
					if _, exits := prev.Body.List[len(prev.Body.List)-1].(*ast.ReturnStmt); exits {
						guards = append(guards, guardText(info, prev.Cond, true))
					}
				}
			}
		case *ast.IfStmt:
			if child == n.Body || child == n.Else {
				guards = append(guards, guardText(info, n.Cond, child == n.Else))
			}
		case *ast.BinaryExpr:
			if child == n.Y && (n.Op == token.LAND || n.Op == token.LOR) {
				guards = append(guards, guardText(info, n.X, n.Op == token.LOR))
			}
		case *ast.ForStmt, *ast.RangeStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt, *ast.FuncLit:
			supported = false
		}
	}
	if len(guards) == 0 {
		return "true", supported
	}
	return strings.Join(guards, " && "), supported
}

func guardText(info *types.Info, e ast.Expr, neg bool) string {
	if !neg {
		return types.ExprString(e)
	}
	if cmp, ok := e.(*ast.BinaryExpr); ok && cmp.Op == token.GTR {
		if typ, ok := info.TypeOf(cmp.X).Underlying().(*types.Basic); ok && typ.Info()&types.IsInteger != 0 {
			return types.ExprString(cmp.X) + " <= " + types.ExprString(cmp.Y)
		}
	}
	return "!(" + types.ExprString(e) + ")"
}
