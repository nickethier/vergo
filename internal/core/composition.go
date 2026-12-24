package core

import (
	"go/types"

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
	} else if f == nil || f.Parent() != nil || f.Signature.Recv() != nil && !scalarType(primitive(f.Signature.Recv().Type())) {
		return nil, l.fail(c, "expected a direct scalar helper")
	}
	if f.Signature.Results().Len() != 1 || !scalarType(l.typ(c.Type())) {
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
		t := l.argument(arg.Type())
		switch {
		case scalarType(t):
		case i == 0 && l.p.hasMemory():
			reader = true
		case i == 0 && l.p.genericLoop() && (isSlice(t) || isList(t)):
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
	l.renderSite(e, c.Pos())
	l.p.locations.checks[e] = l.site(c)
	return e, nil
}
