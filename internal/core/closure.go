package core

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A callable has one statically known code pointer. Closure conversion
// appends free variables in SSA binding order. A bound method instead
// takes its captured receiver before the explicit arguments.
type callable struct {
	fn       *ssa.Function
	captures []*Expr
}

func captureScalar(t string) bool { return number(t) || t == "bool" }

// Go captures cells, not values. Snapshot only a single-initialization
// local with no address uses except closure construction and loads.
// env[a] remains absent until the store has executed on this path.
func (l *lowering) captureStorage(env bindings, inst ssa.Instruction) (bool, error) {
	switch v := inst.(type) {
	case *ssa.Call, *ssa.Extract:
		return l.factoryInstruction(env, inst)
	case *ssa.Store:
		if t := l.locals[v.Addr]; t != "" && env[v.Addr] == nil {
			x := l.value(env, v.Val)
			if x == nil || x.Type != t {
				return false, l.fail(v, "unresolved captured scalar")
			}
			env[v.Addr] = x
			return true, nil
		}
	case *ssa.Alloc:
		refs := *v.Referrers()
		if !slices.ContainsFunc(refs, func(i ssa.Instruction) bool { _, ok := i.(*ssa.MakeClosure); return ok }) {
			return false, nil
		}
		t := l.typ(v.Type().Underlying().(*types.Pointer).Elem())
		if !captureScalar(t) || l.p.Writable || l.header != nil || l.loops != nil {
			return false, l.fail(v, "expected acyclic scalar capture")
		}
		stores := 0
		for _, ref := range refs {
			switch r := ref.(type) {
			case *ssa.MakeClosure:
				continue
			case *ssa.Store:
				if r.Addr == v && stores == 0 {
					stores++
					continue
				}
			case *ssa.UnOp:
				if r.Op == token.MUL {
					continue
				}
			}
			return false, l.fail(ref, "mutable or escaping capture")
		}
		l.locals[v] = t
		return true, nil
	case *ssa.MakeClosure:
		if _, ok := l.resolveCallable(env, v); !ok {
			return false, l.fail(v, "unsupported closure binding")
		}
		return true, nil
	}
	return false, nil
}

func (l *lowering) resolveCallable(env bindings, v ssa.Value) (*callable, bool) {
	b := &callable{}
	switch x := v.(type) {
	case *ssa.Function:
		if x.Signature.Recv() != nil {
			return nil, false
		}
		b.fn = x
	case *ssa.MakeClosure:
		f, ok := x.Fn.(*ssa.Function)
		if ok && strings.HasPrefix(f.Synthetic, "bound method wrapper for ") && len(x.Bindings) == 1 {
			// SSA captures the receiver by value at method selection time.
			// Resolve the declared method, never the synthetic wrapper.
			recv := l.value(env, x.Bindings[0])
			obj, ok := f.Object().(*types.Func)
			if !ok || recv == nil || !captureScalar(recv.Type) {
				return nil, false
			}
			method := f.Prog.FuncValue(obj)
			if !scalarFunction(method) || method.Signature.Recv() == nil ||
				!types.Identical(method.Signature.Recv().Type(), x.Bindings[0].Type()) {
				return nil, false
			}
			return &callable{fn: method, captures: []*Expr{recv}}, true
		}
		if !ok || f.Parent() != l.f || len(f.FreeVars) != len(x.Bindings) {
			return nil, false
		}
		b.fn = f
		for i, a := range x.Bindings {
			if _, ok := a.(*ssa.Alloc); !ok || env[a] == nil || l.locals[a] == "" {
				return nil, false
			}
			for _, ref := range *f.FreeVars[i].Referrers() {
				u, ok := ref.(*ssa.UnOp)
				if !ok || u.Op != token.MUL {
					return nil, false
				}
			}
			b.captures = append(b.captures, env[a])
		}
	default:
		return nil, false
	}
	return b, len(b.captures) == len(b.fn.FreeVars) && scalarFunction(b.fn)
}

// Restrict the specialized boundary to scalar values. Thus callbacks
// can fail (including panic) but cannot borrow writable state.
func scalarFunction(f *ssa.Function) bool {
	if f == nil || f.Pkg == nil || f.Synthetic != "" || f.Origin() != nil || f.Signature.Variadic() || f.Signature.TypeParams().Len() != 0 {
		return false
	}
	return callbackSignature(f.Signature, false)
}

// A specialized helper can also borrow one read-only slice. Check its
// concrete signature before switching to the generic origin for lowering.
func callbackSignature(sig *types.Signature, helper bool) bool {
	for i := 0; i < sig.Params().Len(); i++ {
		x := sig.Params().At(i)
		if helper && i == sig.Params().Len()-1 {
			break
		}
		if helper && i == 0 && isSlice(primitive(x.Type())) {
			continue
		}
		if !captureScalar(primitive(x.Type())) {
			return false
		}
	}
	for x := range sig.Results().Variables() {
		if !captureScalar(primitive(x.Type())) {
			return false
		}
	}
	return true
}

func (l *lowering) callsCallback(c *ssa.Call) bool {
	return l.callback != nil && c.Call.Value == l.f.Params[len(l.f.Params)-1]
}

func (l *lowering) callableCall(env bindings, c *ssa.Call) (*Expr, bool, error) {
	args := c.Call.Args
	f := c.Call.StaticCallee()
	var callback, literal *callable
	var typeArgs []types.Type
	var captures []*Expr
	if l.callsCallback(c) {
		literal = l.callback
		f = literal.fn
		for i, x := range literal.captures {
			captures = append(captures, &Expr{Op: "arg", Type: x.Type, ID: len(l.f.Params) - 1 + i})
		}
	} else if _, ok := c.Call.Value.(*ssa.MakeClosure); ok || f != nil && f.Parent() != nil {
		literal, ok = l.resolveCallable(env, c.Call.Value)
		if !ok {
			return nil, true, l.fail(c, "unsupported function literal")
		}
		captures = literal.captures
	} else if f != nil && len(args) > 0 {
		last := args[len(args)-1]
		if _, ok := last.Type().Underlying().(*types.Signature); !ok {
			return nil, false, nil
		}
		var resolved bool
		callback, resolved = l.resolveCallable(env, last)
		sig := f.Signature
		if !resolved || sig.Recv() != nil || sig.Variadic() || !callbackSignature(sig, true) {
			return nil, true, l.fail(c, "unsupported callback")
		}
		if f.Origin() != nil {
			f, typeArgs = l.instance(f)
		}
		if f.Pkg == nil || f.Parent() != nil || f.Synthetic != "" || len(args) != f.Signature.Params().Len() {
			return nil, true, l.fail(c, "unsupported callback")
		}
		f.Pkg.Build()
		if len(f.Params) != len(args) {
			return nil, true, l.fail(c, "missing helper body")
		}
		param := f.Params[len(args)-1]
		for _, ref := range *param.Referrers() {
			use, ok := ref.(*ssa.Call)
			if !ok || use.Call.Value != param || slices.Contains(use.Call.Args, ssa.Value(param)) {
				return nil, true, l.fail(c, "callback must be called directly")
			}
		}
		captures = callback.captures
		args = args[:len(args)-1]
	} else {
		return nil, false, nil
	}
	if l.p.Writable || (l.header != nil || l.loops != nil) && !l.callsCallback(c) {
		return nil, true, l.fail(c, "callable requires acyclic value control")
	}
	e := &Expr{Op: "call", Type: l.typ(c.Type()), ID: len(l.p.Callees)}
	for _, arg := range args {
		x := l.value(env, arg)
		if x == nil || !captureScalar(x.Type) && !(callback != nil && len(e.Args) == 0 && isSlice(x.Type)) {
			return nil, true, l.fail(c, "unresolved scalar argument")
		}
		e.Args = append(e.Args, x)
	}
	if literal != nil && f.Signature.Recv() != nil {
		e.Args = append(captures, e.Args...)
	} else {
		e.Args = append(e.Args, captures...)
	}
	// Do not reuse the direct-call cache keyed only by helper identity:
	// the same helper may be called with different code and environments.
	if id, found := l.callees[f]; found && callback == nil {
		e.ID = id
	} else {
		p, err := l.lowerBound(f, false, callback, literal, typeArgs...)
		if err != nil {
			return nil, true, err
		}
		if p.Writable {
			return nil, true, l.fail(c, "writable callback helper")
		}
		if callback != nil && p.genericLoop() {
			l.callbackLoop = p
		}
		if callback == nil {
			l.callees[f] = e.ID
		}
		l.p.Callees = append(l.p.Callees, p)
	}
	if len(l.p.Callees[e.ID].Results) != 1 {
		e.Type = "tuple"
	}
	return e, true, nil
}

// A forwarding tail call adds no visits. Reuse the helper's frame only
// when every input (including the environment) occupies its original slot.
func (l *lowering) tailSearch() (*Program, error) {
	p, q := l.p, l.callbackLoop
	n := p.Entry
	if len(l.graph.active) != 1 || p.capabilities() != valueIR || len(p.Callees) != 1 || len(p.TypeArgs) != 0 ||
		n.Kind != "return" || len(n.Checks) != 1 || len(n.Values) != 1 || n.Values[0] != n.Checks[0] ||
		!slices.Equal(p.Inputs, q.Inputs) || !slices.Equal(p.Results, q.Results) || len(n.Values[0].Args) != len(p.Inputs) {
		return nil, fmt.Errorf("%s: expected forwarding tail call to callback loop", l.f)
	}
	for i, x := range n.Values[0].Args {
		if x.Op != "arg" || x.ID != i {
			return nil, fmt.Errorf("%s: expected forwarded callback inputs", l.f)
		}
	}
	q.Erased |= p.Erased
	q.InlinedLoop = q.Package + "." + q.Function
	q.Package, q.Function = p.Package, p.Function
	q.locations.function = p.locations.function
	return q, nil
}
