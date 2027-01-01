package native

import (
	"context"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/logic"
)

// Each arc stores the operands of one primitive equality step, together
// with the orientation needed to travel from this node to its neighbor.
type arc struct {
	to, a, b uint32
	tag      byte
	reverse  bool
}

type literal struct {
	sort  logic.Sort
	value uint64
}

// Build a sparse graph of derivable equalities between existing nodes.
// Never synthesize extra expressions or treat dependencies as premises.
func graph(ctx context.Context, s logic.Spec) ([][]arc, error) {
	edges := make([][]arc, len(s.Nodes))
	add := func(left, right uint32, tag byte, a, b uint32) {
		edges[left] = append(edges[left], arc{right, a, b, tag, false})
		edges[right] = append(edges[right], arc{left, a, b, tag, true})
	}
	constants := map[literal]uint32{}
	for i, n := range s.Nodes {
		if n.Op == logic.Const {
			constants[literal{n.Sort, n.Value}] = uint32(i)
		}
	}
	for i, n := range s.Nodes {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		a := uint32(i)
		if tag, b := reduce(s.Nodes, a); tag != 0 {
			add(a, b, tag, a, 0)
		}
		if b, ok := certificate.Identity(s.Nodes, n); ok {
			add(a, b, format.Identity, a, 0)
		}
		if value, ok := certificate.Fold(s.Nodes, n); ok {
			if b, exists := constants[literal{n.Sort, value}]; exists {
				add(a, b, format.Fold, a, b)
			}
		}
	}
	for i, id := range s.Assumptions {
		if h := s.Nodes[id]; h.Op == logic.Eq {
			add(h.Args[0], h.Args[1], format.HypEq, uint32(i), 0)
		}
	}
	return edges, nil
}

// Search backwards from the right side so each discovered node records
// the next proof step towards the target. If no path exists, strip one
// matching operator with exactly one different child and try again.
// Limit total visits across all depths, including cyclic assumptions.
func (p *proof) extended(ctx context.Context, s logic.Spec) (bool, error) {
	edges, err := graph(ctx, s)
	if err != nil {
		return false, err
	}
	goal := s.Nodes[s.Conclusion]
	l, r := goal.Args[0], goal.Args[1]
	var parents [][2]uint32
	next := make([]arc, len(edges))
	seen := make([]int, len(edges))
	queue := make([]uint32, 0, len(edges))
	work := 8 * format.MaxSteps
	for depth := 1; ; depth++ {
		queue = append(queue[:0], r)
		seen[r] = depth
		for i := 0; i < len(queue) && seen[l] != depth; i++ {
			if err := ctx.Err(); err != nil {
				return false, err
			}
			current := queue[i]
			work -= 1 + len(edges[current])
			if work < 0 {
				return false, logic.ErrLimit
			}
			for _, e := range edges[current] {
				if seen[e.to] == depth {
					continue
				}
				seen[e.to] = depth
				queue = append(queue, e.to)
				neighbor := e.to
				e.to, e.reverse = current, !e.reverse
				next[neighbor] = e
			}
		}
		if seen[l] == depth {
			break
		}
		a, b, ok := certificate.Difference(s.Nodes[l], s.Nodes[r])
		if !ok {
			return false, nil
		}
		parents = append(parents, [2]uint32{l, r})
		l, r = a, b
	}
	// A simple path uses at most three steps per edge and each outer
	// congruence consumes the immediately preceding equality.
	var eq uint32
	for l != r {
		if err := ctx.Err(); err != nil {
			return false, err
		}
		if int(p.count)+3+len(parents)+1 > format.MaxSteps {
			return false, logic.ErrLimit
		}
		e := next[l]
		first := p.count == 0
		var step uint32
		if e.tag == format.Fold {
			step = p.emit(e.tag, e.a, e.b)
		} else {
			step = p.emit(e.tag, e.a)
		}
		if e.reverse {
			step = p.emit(format.Symm, step)
		}
		if !first {
			step = p.emit(format.Trans, eq, step)
		}
		eq = step
		l = e.to
	}
	for i := len(parents) - 1; i >= 0; i-- {
		if err := ctx.Err(); err != nil {
			return false, err
		}
		eq = p.emit(format.Congr, parents[i][0], parents[i][1])
	}
	p.emit(format.EqTrue, s.Conclusion, eq)
	return true, nil
}
