package core

import "golang.org/x/tools/go/ssa"

// A call in a loop consumes no additional loop fuel. A call amid snapshot
// writes must never fail, since those roots cannot report partial writes.
// Check the entire validated helper graph, including calls with unused results.
func (s effectSummary) totalScalarHelper() bool {
	return s.SingleScalar && !s.MayPanic
}

// Retain real call edges, specialization and source sites. Resolve the
// optional leading snapshot here, before ordinary scalar lowering.
// The validator establishes totality once the child IR is structurally valid.
func (l *lowering) compositionCall(env bindings, c *ssa.Call, states [2]*Expr) (*Expr, error) {
	f := c.Call.StaticCallee()
	if l.callsCallback(c) {
		f = l.callback.fn
	} else if f == nil || f.Parent() != nil || f.Signature.Recv() != nil {
		return nil, l.fail(c, "expected a direct scalar helper")
	}
	if f.Signature.Results().Len() != 1 || !scalarType(l.typ(c.Type())) {
		return nil, l.fail(c, "expected a direct scalar helper")
	}
	reader := false
	for i, arg := range c.Call.Args {
		t := l.typ(arg.Type())
		switch {
		case scalarType(t):
		case i == 0 && l.p.HasMemoryPair():
			reader = true
		case i == 0 && l.p.genericLoop() && isSlice(t):
		default:
			return nil, l.fail(c, "expected scalar helper arguments after an optional read-only input")
		}
	}
	var e *Expr
	var err error
	if reader {
		e, err = l.snapshotCall(env, c, f, states)
	} else {
		e, err = l.call(env, c)
	}
	if err != nil {
		return nil, err
	}
	l.renderSite(e, c.Pos())
	l.p.locations.checks[e] = l.site(c)
	return e, nil
}
