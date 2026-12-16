package core

import (
	"go/token"
	"go/types"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// The acyclic walker clones bindings at branches and resolves phis on
// predecessor edges. Each path therefore has one concrete dynamic type.
// Tokens are private to lowering. Only ordinary values and calls reach IR.
type interfaceBox struct {
	dynamic types.Type
	addr    *ssa.Alloc
	payload *Expr
}

func (l *lowering) box(env bindings, v *ssa.MakeInterface) error {
	if l.header != nil || l.loops != nil || l.p.Writable || l.p.HasMemoryPair() || l.p.WritableReceiver || l.readOnly != nil {
		return l.fail(v, "expected a read-only acyclic interface call")
	}
	b := interfaceBox{dynamic: types.Unalias(v.X.Type())}
	switch t := b.dynamic.(type) {
	case *types.Named:
		b.payload = l.value(env, v.X)
		if !packageType(t) || b.payload == nil {
			return l.fail(v, "expected a named slice or record")
		}
		if !isSlice(b.payload.Type) {
			if _, err := snapshotReceiver(types.NewPointer(t)); err != nil {
				return l.fail(v, "expected a scalar record")
			}
		}
	case *types.Pointer:
		if _, err := snapshotReceiver(t); err != nil {
			return l.fail(v, "expected a pointer to a scalar record")
		}
		if c, ok := v.X.(*ssa.Const); !ok || !c.IsNil() {
			a, ok := v.X.(*ssa.Alloc)
			if !ok || env[a] == nil {
				return l.fail(v, "expected a local record address")
			}
			b.addr = a
		}
	default:
		return l.fail(v, "unsupported dynamic type")
	}
	if l.boxes == nil {
		l.boxes = make(map[*Expr]interfaceBox)
	}
	env[v] = &Expr{Op: "box"}
	l.boxes[env[v]] = b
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
	for _, pair := range [][2]ssa.Value{{v.X, v.Y}, {v.Y, v.X}} {
		if e := env[pair[0]]; e != nil && e.Op == "asserted-pointer" {
			c, ok := pair[1].(*ssa.Const)
			if !ok || !c.IsNil() {
				return false
			}
			env[v] = interfaceBool((e.Value == "nil") == (v.Op == token.EQL))
			return true
		}
	}
	x, ok := l.interfaceValue(env, v.X)
	y, other := l.interfaceValue(env, v.Y)
	if !ok || !other {
		return false
	}
	if x.dynamic == nil || y.dynamic == nil {
		env[v] = interfaceBool((x.dynamic == y.dynamic) == (v.Op == token.EQL))
		return true
	}
	same := types.Identical(x.dynamic, y.dynamic)
	if same {
		if _, ptr := x.dynamic.(*types.Pointer); ptr {
			same = x.addr == y.addr
		} else {
			if !types.Comparable(x.dynamic) {
				return false
			}
			env[v] = &Expr{Op: v.Op.String(), Type: "bool", Args: []*Expr{x.payload, y.payload}}
			return true
		}
	}
	env[v] = interfaceBool(same == (v.Op == token.EQL))
	return true
}

func interfaceBool(b bool) *Expr {
	return &Expr{Op: "const", Type: "bool", Value: strconv.FormatBool(b)}
}

// SSA represents a concrete type switch as a chain of comma-ok assertions.
// Populate the extracts in this path's environment, including the Go zero
// on failure. Pointer results are opaque and can only be tested for nil.
func (l *lowering) assertConcrete(env bindings, v *ssa.TypeAssert) error {
	b, ok := l.interfaceValue(env, v.X)
	if !ok || !v.CommaOk {
		return l.fail(v, "expected a closed comma-ok assertion")
	}
	match := b.dynamic != nil && types.Identical(b.dynamic, v.AssertedType)
	var result *Expr
	switch t := types.Unalias(v.AssertedType).(type) {
	case *types.Named:
		if _, err := snapshotReceiver(types.NewPointer(t)); err == nil {
			result = l.zeroRecord(l.typ(t))
			if match {
				result = b.payload
			}
		}
	case *types.Pointer:
		if _, err := snapshotReceiver(t); err == nil {
			result = &Expr{Op: "asserted-pointer"}
			if !match || b.addr == nil {
				result.Value = "nil"
			}
		}
	}
	if result == nil {
		return l.fail(v, "expected a concrete record or pointer assertion")
	}
	for _, use := range *v.Referrers() {
		x, ok := use.(*ssa.Extract)
		if !ok {
			return l.fail(v, "expected assertion extracts")
		}
		if x.Index == 0 {
			env[x] = result
		} else {
			env[x] = interfaceBool(match)
		}
	}
	return nil
}

// A local pointer can be boxed repeatedly. Keep its SSA allocation identity
// and read the live record only at dispatch. Exclude zero-size objects since
// Go permits distinct zero-size allocations to compare equal.
func boxedLocal(a *ssa.Alloc) bool {
	t, err := snapshotReceiver(a.Type())
	if err != nil {
		return false
	}
	nonempty := false
	for f := range t.Underlying().(*types.Struct).Fields() {
		nonempty = nonempty || isReceiverScalar(f.Type())
	}
	boxed := false
	for _, use := range *a.Referrers() {
		switch x := use.(type) {
		case *ssa.MakeInterface:
			boxed = true
		case *ssa.FieldAddr:
			if !localAccesses(x, true) {
				return false
			}
		case *ssa.Store:
			if x.Addr != a {
				return false
			}
		default:
			return false
		}
	}
	return boxed && nonempty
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
		return nil, nil, l.fail(c, "expected a single-result declared method")
	}
	if _, ptr := b.dynamic.(*types.Pointer); ptr {
		if b.addr == nil || env[b.addr] == nil {
			return nil, nil, l.fail(c, "expected a non-nil local pointer receiver")
		}
		return f, env[b.addr], nil
	}
	return f, b.payload, nil
}
