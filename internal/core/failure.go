package core

import "slices"

// Preserve nil placeholders and canonicalize aliases on both exits.
func (l *lowering) projectRoots(env bindings) []*Expr {
	result := make([]*Expr, len(l.objects))
	for i, j := range l.objects {
		if j == absent {
			j = i
		}
		result[i] = env[l.store.cells[j]]
	}
	return result
}

// A later partition may discover a failure after a visible write. Keep
// snapshots until the entire tree has selected its result convention.
func (p *Program) trimFailureState(n *Node) {
	if n == nil || p.FailureState {
		return
	}
	n.OnFailure = nil
	if n.Kind == "panic" {
		n.Values = nil
	}
	p.trimFailureState(n.Yes)
	p.trimFailureState(n.No)
}

func (f *frame) failure(state []*Expr, r Execution) (Execution, error) {
	vs, err := f.values(state)
	if err != nil {
		return Execution{}, err
	}
	for i := range vs {
		vs[i] = cloneSnapshot(vs[i])
	}
	r.PostState = vs
	return r, nil
}

// Calls produce a value only on a normal exit. Keep an interrupted
// invocation intact until its ordered check projects the caller state.
type callFailure struct{ Execution }

func (f *callFailure) Error() string { return f.Cause.Error() }

func (f *frame) checkFailure(n *Node, i int, site FaultSite, err error) (Execution, error) {
	p, e := f.p, n.Checks[i]
	var r Execution
	if failed, ok := err.(*callFailure); ok {
		r = failed.Execution
		r.Trace = append(r.Trace, site)
	} else {
		var fault error
		r, fault = p.exit(site, nil, err)
		if fault != nil {
			return Execution{}, fault
		}
	}
	if r.Status != Panicked {
		return r, nil
	}
	switch {
	case n.Kind == "propagate" && i == len(n.Checks)-1:
		// Only the failure projection can read the callee's final store.
		// The call did not produce a normal result.
		if f.effects == nil {
			f.effects = make(map[int]Value)
		}
		f.effects[e.Site] = Value{Fields: r.PostState}
		return f.failure(n.Values, r)
	case p.genericLoop() && p.Writable && r.Cause == ErrBounds:
		state, fault := f.expr(e.Args[0])
		if fault != nil {
			return Execution{}, fault
		}
		r.PostState = []Value{{Slice: slices.Clone(state.Slice)}}
	case p.FailureState:
		return f.failure(n.OnFailure[i], r)
	default:
		r.PostState = nil
	}
	return r, nil
}
