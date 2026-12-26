package core

import (
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Roots without failure snapshots require total scalar helpers. Check the
// entire validated graph, including calls with unused results.
func (s effectSummary) totalScalarHelper() bool {
	return s.SingleScalar && !s.MayPanic
}

// Retain real call edges, specialization and source sites. Resolve the
// optional leading snapshot here, before ordinary scalar lowering.
// Validation checks the allowed effects after checking the child IR.
func (l *lowering) compositionCall(env bindings, c *ssa.Call) (*Expr, error) {
	f := c.Call.StaticCallee()
	if l.callsCallback(c) {
		f = l.callback.fn
	} else if f == nil {
		f = l.functions[c.Call.Value]
	}
	if c.Call.IsInvoke() && l.variants != nil && l.p.genericLoop() {
		method, receiver, err := l.dispatch(env, c)
		if err != nil {
			return nil, err
		}
		if t := receiver.Type; !scalarType(t) && t != "string" && !l.p.readableValue(t) {
			return nil, l.fail(c, "expected a direct scalar helper")
		}
		f = method
	} else if f == nil || !l.callsCallback(c) && f.Parent() != nil || f.Signature.Recv() != nil && !scalarType(primitive(f.Signature.Recv().Type())) && !isMap(l.argument(f.Signature.Recv().Type())) && !l.copiedArgument(c.Call.Args[0]) && !l.loopArgument(c.Call.Args[0]) && l.staticArgument(c.Call.Args[0]) == nil {
		return nil, l.fail(c, "expected a direct scalar helper")
	}
	// An ordinary loop can use every result that is a value.
	values := l.p.genericLoop() && !l.p.hasMemory() && f.Signature.Results().Len() != 0
	for r := range f.Signature.Results().Variables() {
		values = values && l.p.readableValue(l.argument(r.Type()))
	}
	element := l.p.genericLoop() && !l.p.hasMemory() && returnsElement(f)
	if !values && !element && (f.Signature.Results().Len() != 1 || !scalarType(l.typ(c.Type()))) {
		return nil, l.fail(c, "expected a direct scalar helper")
	}
	reader := false
	for i, arg := range c.Call.Args {
		if i == len(c.Call.Args)-1 && l.p.genericLoop() && !l.p.hasMemory() {
			// callableCall checks the concrete signature and binds the
			// statically known callback before constructing the call edge.
			if _, ok := arg.Type().Underlying().(*types.Signature); ok {
				continue
			}
		}
		if l.knownFunction(arg) != nil || l.staticArgument(arg) != nil {
			continue
		}
		if ref, _ := l.refArgument(env, arg); ref != nil {
			continue
		}
		t := l.argument(arg.Type())
		switch {
		case scalarType(t), l.copiedArgument(arg):
		case l.loopArgument(arg):
		case i == 0 && l.p.hasMemory():
			reader = true
		case l.p.genericLoop() && !l.p.hasMemory() && (isSlice(t) || isList(t)), isMap(t):
			// Nothing here can write a map. Slices can overlap, and checkOwnedSlices
			// rejects a call that may overwrite one of them.
		default:
			return nil, l.fail(c, "expected scalar helper arguments after an optional read-only input")
		}
	}
	var e *Expr
	var err error
	if reader {
		e, err = l.snapshotCall(env, c, f)
	} else {
		e, err = l.call(env, c)
	}
	if err != nil {
		return nil, err
	}
	if slices.ContainsFunc(c.Call.Args, l.copiedArgument) && !l.p.callee(e.ID).copyHelper() {
		return nil, l.fail(c, "function that takes a copied struct or string, and can panic or calls something without a single scalar result")
	}
	if element && l.refs[c] == nil {
		return nil, l.fail(c, "function that returns a pointer to something else than a fixed slice")
	}
	l.renderSite(e, c.Pos())
	l.p.locations.checks[e] = l.site(c)
	return e, nil
}

// loopArgument reports whether v is a string, a slice or a struct of values
// and maps in an ordinary loop, which passes it like a scalar.
func (l *lowering) loopArgument(v ssa.Value) bool {
	t := l.argument(v.Type())
	return l.p.genericLoop() && (t == "string" || !l.p.hasMemory() && l.p.readableValue(t) && !isMap(t))
}

// copiedArgument reports whether v is a string or a copy of a struct in a
// function with pointer inputs. Neither has an identity, so a call takes it
// like a scalar.
func (l *lowering) copiedArgument(v ssa.Value) bool {
	t := l.typ(v.Type())
	_, record := l.p.Records[t]
	return (record || t == "string") && l.p.hasMemory() && !l.p.HasMaps() && !l.p.genericLoop()
}
