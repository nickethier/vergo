package core

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A call can pass a declared function on, as in
// strings.TrimFunc(s, unicode.IsSpace). The callee then gets a separate model
// for that function, which has no parameter for it. A literal or a bound
// method can have captures, so callableCall handles those.

// knownFunction returns the declared function that v always is, or nil.
func (l *lowering) knownFunction(v ssa.Value) *ssa.Function {
	if f := l.functions[v]; f != nil {
		return f
	}
	f, ok := v.(*ssa.Function)
	if !ok || f.Parent() != nil || f.Synthetic != "" || f.Pkg == nil || f.Signature.Recv() != nil ||
		f.Signature.Variadic() || f.Signature.TypeParams().Len() != 0 || f.Origin() != nil {
		return nil
	}
	return f
}

// passesFunction reports whether c passes a declared function in a way that
// callableCall does not support: not as the last argument, or to a function
// that takes strings or passes it on.
func (l *lowering) passesFunction(c *ssa.Call) bool {
	f := c.Call.StaticCallee()
	if f == nil || f.Pkg == nil || f.Parent() != nil || f.Signature.Recv() != nil || f.Signature.Variadic() ||
		f.Signature.TypeParams().Len() != 0 || f.Origin() != nil {
		return false
	}
	last, passes := len(c.Call.Args)-1, false
	for i, a := range c.Call.Args {
		if _, ok := a.Type().Underlying().(*types.Signature); !ok {
			continue
		}
		if l.knownFunction(a) == nil {
			return false
		}
		passes = passes || i != last || l.functions[a] != nil || !callbackSignature(f.Signature, true)
	}
	if passes || last < 0 || l.knownFunction(c.Call.Args[last]) == nil {
		return passes
	}
	buildPackage(f.Pkg)
	return len(f.Params) > last && slices.ContainsFunc(*f.Params[last].Referrers(), func(ref ssa.Instruction) bool {
		use, ok := ref.(*ssa.Call)
		return ok && slices.Contains(use.Call.Args, ssa.Value(f.Params[last]))
	})
}

// readsBytes reports whether v is a []byte(s) in a loop whose bytes and length
// are only read, as in a range over it. It can then stand for s itself.
func (l *lowering) readsBytes(v ssa.Value) bool {
	c, ok := v.(*ssa.Convert)
	if !ok || !l.p.genericLoop() || l.typ(c.X.Type()) != "string" || l.typ(c.Type()) != "[]uint8" {
		return false
	}
	for _, ref := range *c.Referrers() {
		switch r := ref.(type) {
		case *ssa.IndexAddr:
			if slices.ContainsFunc(*r.Referrers(), func(use ssa.Instruction) bool {
				load, ok := use.(*ssa.UnOp)
				return !ok || load.Op != token.MUL
			}) {
				return false
			}
		case *ssa.Call:
			if b, ok := r.Call.Value.(*ssa.Builtin); !ok || b.Name() != "len" {
				return false
			}
		case *ssa.DebugRef:
		default:
			return false
		}
	}
	return true
}
