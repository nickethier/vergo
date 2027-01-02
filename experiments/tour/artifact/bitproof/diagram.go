// Package bitproof turns finite scalar goals into propositional proofs.
// The trusted path consists of the bit translation, reduced decision nodes,
// and local Shannon inference checks. It never invokes the search algorithm.
package bitproof

import (
	"context"

	"github.com/nickethier/vergo/experiments/tour/artifact/logic"
	"github.com/nickethier/vergo/experiments/tour/artifact/proofpath"
)

// Edges 0 and 1 are false and true. The low bit complements the function
// named by the remaining bits. Variables increase strictly down every path.
type edge uint32
type node struct {
	variable  int
	low, high edge
}
type pair struct{ x, y edge }

// Limit recursion depth (one variable per Shannon split), cumulative gate
// work, and record count independently of the original logic budgets.
const (
	maxInputs  = 512
	maxNodes   = 4096
	maxGates   = 1 << 20
	recordSize = 12
	maxRecords = (proofpath.MaxPayload - len(logic.ID{})) / recordSize
)

type diagram struct {
	nodes  []node
	unique map[node]edge
	inputs []word
}

func newDiagram(s logic.Spec) (*diagram, error) {
	if len(s.Nodes) == 0 {
		return nil, proofpath.ErrInvalid
	}
	if len(s.Nodes) > maxNodes || len(s.Inputs) > maxInputs {
		return nil, logic.ErrLimit
	}
	d := &diagram{nodes: []node{{variable: maxInputs}}, unique: map[node]edge{}}
	bits := 0
	for _, t := range s.Inputs {
		width := max(1, t.Bits())
		bits += width
		if bits > maxInputs {
			return nil, logic.ErrLimit
		}
		d.inputs = append(d.inputs, make(word, width))
	}
	// Interleave like-positioned bits across operands, low to high.
	for bit := 0; bit < 64; bit++ {
		for _, x := range d.inputs {
			if bit < len(x) {
				x[bit] = d.join(len(d.nodes)-1, 0, 1)
			}
		}
	}
	return d, nil
}

// Intern only nodes with an uncomplemented low edge. Equal branches
// have no dependence on the split variable.
func (d *diagram) join(variable int, low, high edge) edge {
	if low == high {
		return low
	}
	neg := low & 1
	n := node{variable, low ^ neg, high ^ neg}
	e, ok := d.unique[n]
	if !ok {
		e = edge(len(d.nodes)) << 1
		d.unique[n] = e
		d.nodes = append(d.nodes, n)
	}
	return e ^ neg
}

func ordered(a, b edge) pair {
	if a > b {
		return pair{b, a}
	}
	return pair{a, b}
}

// Trivial ANDs can be justified locally without a split.
func (p pair) trivial() (edge, bool) {
	switch {
	case p.x == 0 || p.x^1 == p.y:
		return 0, true
	case p.x == 1 || p.x == p.y:
		return p.y, true
	}
	return 0, false
}

func (d *diagram) split(p pair) (int, pair, pair) {
	v := min(d.nodes[p.x>>1].variable, d.nodes[p.y>>1].variable)
	cofactor := func(e edge) (edge, edge) {
		n := d.nodes[e>>1]
		if n.variable != v {
			return e, e
		}
		return n.low ^ (e & 1), n.high ^ (e & 1)
	}
	l, h := cofactor(p.x)
	a, b := cofactor(p.y)
	return v, ordered(l, a), ordered(h, b)
}

// Follow a path to false. An input not tested on this path can be zero.
func (d *diagram) witness(e edge) []uint64 {
	var assignment [maxInputs]bool
	for e > 1 {
		n := d.nodes[e>>1]
		lo := n.low ^ (e & 1)
		if lo != 1 {
			e = lo
			continue
		}
		assignment[n.variable] = true
		e = n.high ^ (e & 1)
	}
	values := make([]uint64, len(d.inputs))
	for i, x := range d.inputs {
		for j, b := range x {
			if assignment[d.nodes[b>>1].variable] {
				values[i] |= 1 << j
			}
		}
	}
	return values
}

type work struct {
	ctx       context.Context
	err       error
	remaining int
}

func (w *work) charge() bool {
	if w.err != nil {
		return false
	}
	w.remaining--
	if w.remaining < 0 {
		w.err = logic.ErrLimit
	} else if w.remaining%256 == 0 {
		w.err = w.ctx.Err()
	}
	return w.err == nil
}
