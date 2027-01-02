package modstate

import (
	"go/ast"
	"go/types"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/structured"
)

// identity accepts only the local declaration func F(v uint64) uint64
// { return v }. No result property or inferred effect is trusted.
func (l *rangeModel) identity(expr ast.Expr) bool {
	call, ok := expr.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 || !l.ref(call.Args[0], l.element) {
		return false
	}
	id, ok := call.Fun.(*ast.Ident)
	if !ok {
		return false
	}
	info := l.pkg.TypesInfo
	fn, ok := info.Uses[id].(*types.Func)
	if !ok || fn.Pkg() != l.pkg.Types || fn.Parent() != l.pkg.Types.Scope() {
		return false
	}
	sig := fn.Signature()
	word := types.Typ[types.Uint64]
	if sig.Recv() != nil || sig.TypeParams().Len() != 0 || sig.Variadic() || sig.Params().Len() != 1 || sig.Results().Len() != 1 ||
		!types.Identical(sig.Params().At(0).Type(), word) || !types.Identical(sig.Results().At(0).Type(), word) {
		return false
	}
	for _, file := range l.pkg.Syntax {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || info.Defs[fd.Name] != fn || fd.Body == nil || len(fd.Body.List) != 1 {
				continue
			}
			r, ok := fd.Body.List[0].(*ast.ReturnStmt)
			if ok && len(r.Results) == 1 && l.ref(r.Results[0], sig.Params().At(0)) {
				l.callee, l.callAt = fd, call.Lparen
				return true
			}
		}
	}
	return false
}

func (l *rangeModel) bindCall(src mc.Source) error {
	ds, err := mc.External(src, mc.LowerPredicate)
	if err != nil {
		return err
	}
	fn := l.pkg.TypesInfo.Defs[l.callee.Name].(*types.Func)
	for _, d := range ds {
		if d.Target != mc.TargetOf(fn, nil) {
			continue
		}
		for _, c := range d.Clauses {
			if c.Kind != mc.Requires {
				return structured.ErrUnsupported
			}
		}
		if len(d.Clauses) > 0 {
			l.requires = d.Clauses
			return nil
		}
	}
	return structured.ErrUnsupported
}

// Relocate the predicate DAG into the loop goal without mutating the
// declaration. Its only argument becomes the arbitrary current element.
func iterationPredicate(dst *logic.Spec, goal *logic.Obligation, element uint32) (uint32, error) {
	s := goal.Spec()
	if s.Width != dst.Width || len(s.Inputs) != 1 || s.Inputs[0] != logic.BV64 || len(s.Dependencies)+len(s.Assumptions) != 0 {
		return 0, structured.ErrUnsupported
	}
	if len(dst.Nodes)+len(s.Nodes) > logic.MaxItems {
		return 0, logic.ErrLimit
	}
	base := uint32(len(dst.Nodes))
	for _, n := range s.Nodes {
		if n.Op == logic.Arg {
			n = dst.Nodes[element]
		}
		for j := range n.Args {
			n.Args[j] += base
		}
		dst.Nodes = append(dst.Nodes, n)
	}
	return base + s.Conclusion, nil
}
