package core

import (
	"golang.org/x/tools/go/ssa"
)

// A call in a loop consumes no additional loop fuel. A call amid snapshot
// writes must never fail, since those roots cannot report partial writes.
// Check the entire validated helper graph, including calls with unused results.
func totalScalarHelper(q *Program) bool {
	return pureScalar(q) && !mayPanic(q) && scalarBodies(q)
}

func scalarBodies(q *Program) bool {
	if q.capabilities() != valueIR || len(q.Results) != 1 || len(q.Records) != 0 ||
		visitExpressions(q, func(e *Expr) bool { return !scalarType(e.Type) }) {
		return false
	}
	for _, child := range q.Callees {
		if !scalarBodies(child) {
			return false
		}
	}
	return true
}

// Retain real call edges, specialization and source sites. Reject borrows
// before ordinary call lowering can rewrite an address into a scalar ABI.
// The validator establishes totality once the child IR is structurally valid.
func (l *lowering) compositionCall(env bindings, c *ssa.Call) (*Expr, error) {
	f := c.Call.StaticCallee()
	if f == nil || f.Parent() != nil || f.Signature.Recv() != nil || f.Signature.Results().Len() != 1 || !scalarType(l.typ(c.Type())) {
		return nil, l.fail(c, "expected a direct scalar helper")
	}
	for _, arg := range c.Call.Args {
		if !scalarType(l.typ(arg.Type())) {
			return nil, l.fail(c, "expected scalar helper arguments")
		}
	}
	e, err := l.call(env, c)
	if err != nil {
		return nil, err
	}
	l.renderSite(e, c.Pos())
	l.p.locations.checks[e] = l.site(c)
	return e, nil
}
