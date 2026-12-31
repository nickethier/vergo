package core

import (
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
	// instance is the cache key. fn owns the SSA body, which is
	// lowered under typeArgs fixed where the callable was bound.
	instance, fn *ssa.Function
	typeArgs     []types.Type
	captures     []frameSlot
}

// Resolve each capture on the calling path. Factory projections retain a
// live cell, whereas a bound value receiver and immutable inputs are frozen.
func (f callable) captureValues(env bindings) []*Expr {
	values := make([]*Expr, len(f.captures))
	for i, slot := range f.captures {
		values[i] = slot.load(env)
	}
	return values
}

func (l *lowering) target(f *ssa.Function) callable {
	origin, args := l.instance(f)
	return callable{instance: f, fn: origin, typeArgs: args}
}

// Check the concrete signature, even for F[T] under a generic caller.
// A synthetic SSA instance is never used as a substitute body.
func (f callable) signature() *types.Signature {
	if f.fn == nil || f.fn.Pkg == nil || f.fn.Synthetic != "" || f.fn.Signature.Variadic() || f.fn.Signature.TypeParams().Len() != len(f.typeArgs) {
		return nil
	}
	if len(f.typeArgs) == 0 {
		return f.fn.Signature
	}
	sig, err := types.Instantiate(nil, f.fn.Signature, f.typeArgs, true)
	if err != nil {
		return nil
	}
	return sig.(*types.Signature)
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
		// A function that nothing calls does not even read the variable.
		called := slices.ContainsFunc(refs, func(i ssa.Instruction) bool {
			v, ok := i.(*ssa.MakeClosure)
			return ok && !l.ignored[v]
		})
		if !captureScalar(t) && (called || t == "") || l.p.Writable || l.header != nil || l.loops != nil {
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
	var b callable
	switch x := v.(type) {
	case *ssa.Function:
		if x.Signature.Recv() != nil {
			return nil, false
		}
		b = l.target(x)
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
			return &callable{instance: method, fn: method, captures: []frameSlot{frozenValue(recv)}}, true
		}
		if !ok || f.Parent() != l.f || len(f.FreeVars) != len(x.Bindings) {
			return nil, false
		}
		b = l.target(f)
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
			b.captures = append(b.captures, frozenValue(env[a]))
		}
	default:
		return nil, false
	}
	sig := b.signature()
	return &b, sig != nil && len(b.captures) == len(b.fn.FreeVars) && callbackSignature(sig, false)
}

// Restrict the specialized boundary to scalar values. Thus callbacks
// can fail (including panic) but cannot borrow writable state.
func scalarFunction(f *ssa.Function) bool {
	sig := callable{fn: f}.signature()
	return sig != nil && f.Origin() == nil && callbackSignature(sig, false)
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
	if l.functions[c.Call.Value] != nil || l.passesFunction(c) {
		return nil, false, nil
	}
	var callback, literal *callable
	var target callable
	var captures []*Expr
	if l.callsCallback(c) {
		literal = l.callback
		target = *literal
		for i, x := range literal.captures {
			captures = append(captures, &Expr{Op: "arg", Type: x.valueType(), ID: len(l.f.Params) - 1 + i})
		}
	} else if _, ok := c.Call.Value.(*ssa.MakeClosure); ok || f != nil && f.Parent() != nil {
		literal, ok = l.resolveCallable(env, c.Call.Value)
		if !ok {
			return nil, true, l.fail(c, "unsupported function literal")
		}
		target = *literal
		captures = literal.captureValues(env)
	} else if f != nil && len(args) > 0 {
		last := args[len(args)-1]
		if _, ok := last.Type().Underlying().(*types.Signature); !ok || l.ignoredArgument(c, len(args)-1) {
			return nil, false, nil
		}
		if x := l.value(env, last); l.unknown != nil && x != nil && x.Type == dependencyFlag {
			return nil, false, nil // The function that it goes to asks the same unknown code.
		}
		var resolved bool
		callback, resolved = l.resolveCallable(env, last)
		target = l.target(f)
		sig := target.signature()
		if !resolved || sig == nil || sig.Recv() != nil || !callbackSignature(sig, true) {
			return nil, true, l.fail(c, "unsupported callback")
		}
		f = target.fn
		if f.Parent() != nil || len(args) != f.Signature.Params().Len() {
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
		captures = callback.captureValues(env)
		args = args[:len(args)-1]
	} else {
		return nil, false, nil
	}
	if err := l.checkCarry(env, target.fn, c); err != nil {
		return nil, true, err
	}
	boundCall := l.callsCallback(c) || l.p.genericLoop() && callback != nil
	if l.p.Writable || (l.header != nil || l.loops != nil) && !boundCall {
		return nil, true, l.fail(c, "unsupported callable control")
	}
	e := &Expr{Type: l.typ(c.Type())}
	for _, arg := range args {
		x := l.value(env, arg)
		if x == nil || !captureScalar(x.Type) && !(callback != nil && len(e.Args) == 0 && isSlice(x.Type)) {
			return nil, true, l.fail(c, "unresolved scalar argument")
		}
		e.Args = append(e.Args, x)
	}
	if literal != nil && target.fn.Signature.Recv() != nil {
		e.Args = append(captures, e.Args...)
	} else {
		e.Args = append(e.Args, captures...)
	}
	id, err := l.bindCallee(target, false, false, callback, literal)
	if err != nil {
		return nil, true, err
	}
	if l.p.Callees[id].Writable {
		return nil, true, l.fail(c, "writable callback helper")
	}
	if len(l.p.Callees[id].MapVisits) != 0 {
		return nil, true, l.fail(c, rangeInCallee).because(errCalleeRange)
	}
	l.finishCall(e, id)
	return e, true, nil
}
