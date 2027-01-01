package core

import (
	"go/token"
	"go/types"
	"maps"

	"golang.org/x/tools/go/ssa"
)

// The acyclic walker clones bindings at branches and resolves phis on
// predecessor edges. Each path therefore has one concrete dynamic type.
// Tokens are private to lowering. Only ordinary values and calls reach IR.
type interfaceBox struct {
	dynamic  types.Type
	receiver frameSlot
}

func (l *lowering) interfaceToken(op string, b interfaceBox) *Expr {
	if l.boxes == nil {
		l.boxes = make(map[*Expr]interfaceBox)
	}
	token := &Expr{Op: op}
	l.boxes[token] = b
	return token
}

func (l *lowering) box(env bindings, v *ssa.MakeInterface) error {
	if l.header != nil || l.loops != nil || l.p.Writable || l.p.hasMemory() || l.p.WritableReceiver || l.readOnly != nil {
		return l.fail(v, "expected a read-only acyclic interface call")
	}
	b := interfaceBox{dynamic: types.Unalias(v.X.Type())}
	switch t := b.dynamic.(type) {
	case *types.Named:
		payload := l.value(env, v.X)
		if !packageType(t) || payload == nil {
			return l.fail(v, "expected a named slice or record")
		}
		b.receiver = frozenValue(payload)
		if !isSlice(payload.Type) {
			if _, err := snapshotReceiver(types.NewPointer(t)); err != nil {
				return l.fail(v, "expected a scalar record")
			}
		}
	case *types.Pointer:
		record, err := snapshotReceiver(t)
		if err != nil {
			return l.fail(v, "expected a pointer to a scalar record")
		}
		if x := env[v.X]; x != nil && x.Op == "asserted-pointer" {
			ref, ok := l.boxes[x]
			if !ok || !types.Identical(ref.dynamic, t) {
				return l.fail(v, "unresolved asserted receiver")
			}
			b.receiver = ref.receiver
		} else if c, ok := v.X.(*ssa.Const); !ok || !c.IsNil() {
			a, ok := v.X.(*ssa.Alloc)
			if !ok {
				return l.fail(v, "expected a local record address")
			}
			b.receiver = liveCell(a, l.typ(record))
			if b.receiver.load(env) == nil {
				return l.fail(v, "unbound local receiver")
			}
		}
	default:
		return l.fail(v, "unsupported dynamic type")
	}
	env[v] = l.interfaceToken("box", b)
	return nil
}

// types.IsInterface also holds for a type parameter whose underlying
// type is its constraint. Those arguments use ordinary specialization.
func boxedInterfaceType(t types.Type) bool {
	_, param := types.Unalias(t).(*types.TypeParam)
	return !param && types.IsInterface(t) && !isError(t)
}

func nilInterface(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.IsNil() && boxedInterfaceType(c.Type())
}

func (l *lowering) interfaceValue(env bindings, v ssa.Value) (interfaceBox, bool) {
	if nilInterface(v) || env[v] != nil && env[v].Op == "nil-interface" {
		return interfaceBox{}, true
	}
	if env[v] == nil || env[v].Op != "box" {
		return interfaceBox{}, false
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
			ref, known := l.boxes[e]
			if !ok || !c.IsNil() || !known {
				return false
			}
			env[v] = boolLiteral((ref.receiver.key == nil) == (v.Op == token.EQL))
			return true
		}
	}
	x, ok := l.interfaceValue(env, v.X)
	y, other := l.interfaceValue(env, v.Y)
	if !ok || !other {
		return false
	}
	if x.dynamic == nil || y.dynamic == nil {
		env[v] = boolLiteral((x.dynamic == y.dynamic) == (v.Op == token.EQL))
		return true
	}
	same := types.Identical(x.dynamic, y.dynamic)
	if same {
		if _, ptr := x.dynamic.(*types.Pointer); ptr {
			same = x.receiver.key == y.receiver.key
		} else {
			if !types.Comparable(x.dynamic) {
				return false
			}
			env[v] = &Expr{Op: v.Op.String(), Type: "bool", Args: []*Expr{x.receiver.load(env), y.receiver.load(env)}}
			return true
		}
	}
	env[v] = boolLiteral(same == (v.Op == token.EQL))
	return true
}

// SSA represents a concrete type switch as a chain of comma-ok assertions.
// Populate the extracts in this path's environment, including the Go zero
// on failure. An asserted pointer can be tested for nil or boxed again.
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
				result = b.receiver.load(env)
			}
		}
	case *types.Pointer:
		if _, err := snapshotReceiver(t); err == nil {
			ref := interfaceBox{dynamic: t}
			if match {
				ref.receiver = b.receiver
			}
			result = l.interfaceToken("asserted-pointer", ref)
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
			env[x] = boolLiteral(match)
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
	if l.variants != nil {
		return l.variantDispatch(env, c)
	}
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
	receiver := b.receiver.load(env)
	if receiver == nil {
		return nil, nil, l.fail(c, "expected a non-nil local pointer receiver")
	}
	return f, receiver, nil
}

// Only specialize a direct call when its interface operands have already
// been resolved. An interface at an exported entry boundary remains open.
func (l *lowering) closedInterfaceCall(env bindings, c *ssa.Call) bool {
	if _, ok := c.Call.Value.(*ssa.Function); !ok || l.variants != nil {
		return false
	}
	for i, arg := range c.Call.Args {
		if l.ignoredArgument(c, i) {
			continue
		}
		if x := l.value(env, arg); x != nil && x.Type == dependencyFlag {
			continue // The callee asks code from outside too.
		}
		if p, ok := arg.(*ssa.Parameter); boxedInterfaceType(arg.Type()) && !(ok && l.graph.readOnly.concrete[p] != nil) {
			return true
		}
	}
	return false
}

// A request record can cross this frame by value in the read-only pointer
// model. Its pointer fields already carry nilness and contents. The ordinary
// call walker still resolves the method on each path and checks its body.
// Exclude external effects and mutable collections from this specialization.
func (l *lowering) interfaceOperand(t string) bool {
	if scalarType(t) {
		return true
	}
	r, ok := l.p.Records[t]
	return l.pointers && l.unknown == nil && ok && !r.Pointer && !r.Linked &&
		!l.p.holds(t, func(field string) bool { return !scalarType(field) && field != "string" })
}

// Reuse the ordinary walker for a read-only helper. The caller retains
// ownership of live cells. Only the selected token crosses back, so a
// later invocation reloads the caller's current state on that path.
func (l *lowering) interfaceCall(env bindings, c *ssa.Call, b *ssa.BasicBlock, j int, checks []*Expr) (*Node, error) {
	f := c.Call.StaticCallee()
	if l.resume != nil || l.header != nil || l.loops != nil || l.p.capabilities() != valueIR || l.readOnly != nil || l.borrow != nil ||
		f == nil || f.Pkg != l.f.Pkg || f.Parent() != nil || f.Synthetic != "" || f.Origin() != nil || f.TypeParams().Len() != 0 ||
		f.Signature.Recv() != nil || f.Signature.Variadic() || f.Signature.Results().Len() != 1 || l.graph.active[f] {
		return nil, l.fail(c, "expected a direct closed interface helper")
	}
	if !scalarType(primitive(c.Type())) && !boxedInterfaceType(c.Type()) {
		return nil, l.fail(c, "unsupported interface helper result")
	}
	// Restrict helper effects before walking any paths. In particular an
	// invocation must not hide an escaping store or another helper edge.
	for _, block := range f.Blocks {
		if !l.work.charge(len(block.Instrs), maxIRSize) {
			return nil, l.fail(c, "excessive interface helper work").because(errLimit)
		}
		for _, inst := range block.Instrs {
			switch v := inst.(type) {
			case *ssa.Return, *ssa.Phi, *ssa.If, *ssa.Jump, *ssa.BinOp, *ssa.UnOp, *ssa.TypeAssert, *ssa.Extract, *ssa.Field:
			case *ssa.Call:
				if !v.Call.IsInvoke() {
					return nil, l.fail(v, "expected interface invocation")
				}
			default:
				return nil, l.fail(inst, "unsupported operation in interface helper")
			}
		}
	}
	args := bindings{}
	for i, param := range f.Params {
		arg := c.Call.Args[i]
		x := l.frameOperand(env, arg)
		if x == nil {
			return nil, l.fail(c, "unresolved helper operand")
		}
		box, boxed := l.interfaceValue(env, arg)
		if !boxed && (x.Type != l.typ(param.Type()) || !l.interfaceOperand(x.Type)) {
			return nil, l.fail(c, "unsupported helper operand")
		}
		if key := box.receiver.key; key != nil {
			args[key] = box.receiver.load(env)
			if args[key] == nil {
				return nil, l.fail(c, "unbound helper receiver")
			}
		}
		args[param] = x
	}
	child := lowering{
		graph: l.graph, f: f, p: l.p, callees: l.callees, boxes: l.boxes,
		active: map[*ssa.BasicBlock]bool{}, seen: map[*ssa.BasicBlock]bool{},
	}
	return l.enterFrame(&child, c, j, args, checks, func(_ bindings, result frameResult, _ int) (*Node, error) {
		caller := maps.Clone(env)
		caller[c] = result.value
		return l.walkTail(b, j+1, caller, result.checks, nil)
	})
}
