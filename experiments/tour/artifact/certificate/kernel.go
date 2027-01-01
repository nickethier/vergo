package certificate

import (
	"github.com/nickethier/vergo/experiments/tour/artifact/certificate/format"
	"github.com/nickethier/vergo/experiments/tour/artifact/logic"
)

// Each fact holds in the single context fixed by the expected obligation.
// Equal relates same-sort nodes. Holds asserts the truth of a Boolean node.
type fact struct {
	left, right uint32
	equality    bool
	used        bool
}

func equal(a, b uint32) fact { return fact{left: a, right: b, equality: true} }
func holds(p uint32) fact    { return fact{left: p} }

func premise(prior []fact, i uint32) (fact, bool) {
	if i >= uint32(len(prior)) || !prior[i].equality {
		return fact{}, false
	}
	prior[i].used = true
	return prior[i], true
}

// derive checks all certificate references. L1 validation guarantees the
// arity, operand bounds and sorts of nodes reached through the expected DAG.
func derive(s logic.Spec, prior []fact, tag byte, a, b uint32) (fact, bool) {
	switch tag {
	case format.Assume:
		if a < uint32(len(s.Assumptions)) {
			return holds(s.Assumptions[a]), true
		}
	case format.Refl:
		if a < uint32(len(s.Nodes)) {
			return equal(a, a), true
		}
	case format.Symm:
		if f, ok := premise(prior, a); ok {
			return equal(f.right, f.left), true
		}
	case format.Trans:
		f, ok := premise(prior, a)
		g, valid := premise(prior, b)
		if ok && valid && f.right == g.left {
			return equal(f.left, g.right), true
		}
	case format.DoubleNot:
		if a < uint32(len(s.Nodes)) && s.Nodes[a].Op == logic.Not {
			inner := s.Nodes[s.Nodes[a].Args[0]]
			if inner.Op == logic.Not {
				return equal(a, inner.Args[0]), true
			}
		}
	case format.Cancel:
		if a < uint32(len(s.Nodes)) && s.Nodes[a].Op == logic.Sub {
			sub := s.Nodes[a]
			add := s.Nodes[sub.Args[0]]
			if add.Op == logic.Add && add.Args[1] == sub.Args[1] {
				return equal(a, add.Args[0]), true
			}
		}
	case format.Identity:
		if a < uint32(len(s.Nodes)) {
			if j, ok := Identity(s.Nodes, s.Nodes[a]); ok {
				return equal(a, j), true
			}
		}
	case format.Fold:
		if a < uint32(len(s.Nodes)) && b < uint32(len(s.Nodes)) {
			n, literal := s.Nodes[a], s.Nodes[b]
			if v, ok := Fold(s.Nodes, n); ok && literal.Op == logic.Const && literal.Sort == n.Sort && literal.Value == v {
				return equal(a, b), true
			}
		}
	case format.HypEq:
		if a < uint32(len(s.Assumptions)) {
			n := s.Nodes[s.Assumptions[a]]
			if n.Op == logic.Eq {
				return equal(n.Args[0], n.Args[1]), true
			}
		}
	case format.Congr:
		if len(prior) > 0 && a < uint32(len(s.Nodes)) && b < uint32(len(s.Nodes)) {
			l, r, ok := Difference(s.Nodes[a], s.Nodes[b])
			f, eq := premise(prior, uint32(len(prior)-1))
			if ok && eq && f.left == l && f.right == r {
				return equal(a, b), true
			}
		}
	case format.EqTrue:
		if a < uint32(len(s.Nodes)) && s.Nodes[a].Op == logic.Eq {
			args := s.Nodes[a].Args
			if f, ok := premise(prior, b); ok && f.left == args[0] && f.right == args[1] {
				return holds(a), true
			}
		}
	}
	return fact{}, false
}
