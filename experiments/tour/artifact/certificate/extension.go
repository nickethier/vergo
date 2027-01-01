package certificate

import "github.com/nickethier/vergo/experiments/tour/artifact/logic"

// Identity, Fold and Difference describe local inferences over nodes from
// a validated obligation. Search may use them to propose steps. The kernel
// always recomputes the side conditions from the expected obligation.

// Identity returns the surviving child of x+0, 0+x or x-0.
func Identity(nodes []logic.Node, n logic.Node) (uint32, bool) {
	if n.Op != logic.Add && n.Op != logic.Sub {
		return 0, false
	}
	l, r := n.Args[0], n.Args[1]
	if nodes[r].Op == logic.Const && nodes[r].Value == 0 {
		return l, true
	}
	if n.Op == logic.Add && nodes[l].Op == logic.Const && nodes[l].Value == 0 {
		return r, true
	}
	return 0, false
}

// Fold evaluates exactly one original scalar operator on literals. Do
// not implicitly interpret new word widths or signed comparisons.
func Fold(nodes []logic.Node, n logic.Node) (uint64, bool) {
	if len(n.Args) == 0 {
		return 0, false
	}
	var v [3]uint64
	for i, j := range n.Args {
		x := nodes[j]
		if x.Op != logic.Const || (x.Sort != logic.Bool && x.Sort != logic.BV8 && x.Sort != logic.BV64) {
			return 0, false
		}
		v[i] = x.Value
	}
	var truth bool
	switch n.Op {
	case logic.Add, logic.Sub:
		result := v[0] + v[1]
		if n.Op == logic.Sub {
			result = v[0] - v[1]
		}
		if n.Sort == logic.BV8 {
			result &= 255
		}
		return result, true
	case logic.Lt:
		truth = v[0] < v[1]
	case logic.Le:
		truth = v[0] <= v[1]
	case logic.Eq:
		truth = v[0] == v[1]
	case logic.Not:
		truth = v[0] == 0
	case logic.Ite:
		if v[0] == 1 {
			return v[1], true
		}
		return v[2], true
	default:
		return 0, false
	}
	if truth {
		return 1, true
	}
	return 0, true
}

// Difference returns the single ordered operand pair requiring equality.
func Difference(x, y logic.Node) (uint32, uint32, bool) {
	if x.Op != y.Op || x.Sort != y.Sort || x.Value != y.Value || len(x.Args) != len(y.Args) {
		return 0, 0, false
	}
	var l, r uint32
	for i, a := range x.Args {
		if b := y.Args[i]; a != b {
			if l != r {
				return 0, 0, false
			}
			l, r = a, b
		}
	}
	return l, r, l != r
}
