package core

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A callable has one statically known code pointer. Closure conversion
// appends its environment to the ordinary call ABI in SSA binding order.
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
		b.fn = x
	case *ssa.MakeClosure:
		f, ok := x.Fn.(*ssa.Function)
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
	return b, len(b.captures) == len(b.fn.FreeVars) && scalarFunction(b.fn, false)
}

// Restrict the specialized boundary to scalar values. Thus callbacks
// can fail (including panic) but cannot borrow writable state.
func scalarFunction(f *ssa.Function, helper bool) bool {
	if f == nil || f.Pkg == nil || f.Synthetic != "" || f.Origin() != nil || f.Signature.Recv() != nil || f.Signature.Variadic() || f.Signature.TypeParams().Len() != 0 {
		return false
	}
	sig := f.Signature
	for i := 0; i < sig.Params().Len(); i++ {
		x := sig.Params().At(i)
		if helper && i == sig.Params().Len()-1 {
			break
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

func (l *lowering) callableCall(env bindings, c *ssa.Call) (*Expr, bool, error) {
	args := c.Call.Args
	f := c.Call.StaticCallee()
	var callback, literal *callable
	var captures []*Expr
	if l.callback != nil && c.Call.Value == l.f.Params[len(l.f.Params)-1] {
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
		if !resolved || !scalarFunction(f, true) || len(args) != f.Signature.Params().Len() {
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
	if l.p.Writable || l.header != nil || l.loops != nil {
		return nil, true, l.fail(c, "callable requires acyclic value control")
	}
	e := &Expr{Op: "call", Type: l.typ(c.Type()), ID: len(l.p.Callees)}
	for _, arg := range args {
		x := l.value(env, arg)
		if x == nil || !captureScalar(x.Type) {
			return nil, true, l.fail(c, "unresolved scalar argument")
		}
		e.Args = append(e.Args, x)
	}
	e.Args = append(e.Args, captures...)
	// Do not reuse the direct-call cache keyed only by helper identity:
	// the same helper may be called with different code and environments.
	if id, found := l.callees[f]; found && callback == nil {
		e.ID = id
	} else {
		p, err := l.lowerBound(f, false, callback, literal)
		if err != nil {
			return nil, true, err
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
