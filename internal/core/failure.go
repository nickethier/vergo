package core

// Preserve nil placeholders and canonicalize aliases on both exits.
func (l *lowering) pairState(states [2]*Expr) []*Expr {
	result := make([]*Expr, 2)
	for i, j := range l.objects {
		if j == absent {
			j = i
		}
		result[i] = states[j]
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

func (f *frame) failure(state []*Expr, cause error) ([]Value, error) {
	vs, err := f.values(state)
	if err != nil {
		return nil, err
	}
	for i := range vs {
		vs[i] = cloneSnapshot(vs[i])
	}
	return vs, cause
}
