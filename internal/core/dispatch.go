package core

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// The acyclic walker clones bindings at branches and resolves phis on
// predecessor edges. Each path therefore has one concrete dynamic type.
// Tokens are private to lowering: only a resolved call or nil test reaches IR.
type interfaceBox struct {
	dynamic *types.Named
	payload *Expr
}

func (l *lowering) box(env bindings, v *ssa.MakeInterface) error {
	t, ok := types.Unalias(v.X.Type()).(*types.Named)
	x := l.value(env, v.X)
	if !ok || x == nil || !isSlice(x.Type) || !packageType(t) || l.header != nil || l.loops != nil || l.p.Writable || l.p.HasMemoryPair() {
		return l.fail(v, "expected a named slice in a read-only acyclic interface call")
	}
	if l.boxes == nil {
		l.boxes = make(map[*Expr]interfaceBox)
	}
	env[v] = &Expr{Op: "box"}
	l.boxes[env[v]] = interfaceBox{t, x}
	return nil
}

func nilInterface(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.IsNil() && types.IsInterface(c.Type()) && !isError(c.Type())
}

func (l *lowering) interfaceValue(env bindings, v ssa.Value) (interfaceBox, bool) {
	if nilInterface(v) || env[v] != nil && env[v].Op == "nil-interface" {
		return interfaceBox{}, true
	}
	b, ok := l.boxes[env[v]]
	return b, ok
}

func (l *lowering) interfaceTest(env bindings, v *ssa.BinOp) bool {
	if v.Op != token.EQL && v.Op != token.NEQ {
		return false
	}
	x, y := v.X, v.Y
	if nilInterface(x) {
		x, y = y, x
	}
	b, ok := l.interfaceValue(env, x)
	if !ok || !nilInterface(y) {
		return false
	}
	value := "false"
	if (b.dynamic == nil) == (v.Op == token.EQL) {
		value = "true"
	}
	env[v] = &Expr{Op: "const", Type: "bool", Value: value}
	return true
}

func (l *lowering) dispatch(env bindings, c *ssa.Call) (*ssa.Function, *Expr, error) {
	b, ok := l.interfaceValue(env, c.Call.Value)
	if !ok || b.dynamic == nil {
		return nil, nil, l.fail(c, "unresolved interface receiver")
	}
	m := c.Call.Method
	sel := types.NewMethodSet(b.dynamic).Lookup(m.Pkg(), m.Name())
	if sel == nil || len(sel.Index()) != 1 || !types.Identical(sel.Type(), m.Type()) {
		return nil, nil, l.fail(c, "expected a declared interface implementation")
	}
	f := l.f.Prog.MethodValue(sel)
	if f == nil || f.Synthetic != "" || f.Signature.Results().Len() != 1 || !types.Identical(f.Signature.Recv().Type(), b.dynamic) {
		return nil, nil, l.fail(c, "expected a single-result value method")
	}
	return f, b.payload, nil
}
