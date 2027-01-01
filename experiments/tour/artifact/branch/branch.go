// Package branch checks bounded binary case trees over canonical goals.
// Each preorder record is one opcode and a big-endian uint32 operand.
// Splits name an Ite node, followed by its true and false derivations.
// Facts are numbered from the assumptions through the current path.
// A leaf never references facts proved in a different subtree.
package branch

import (
	"context"
	"encoding/binary"
	"slices"

	"github.com/nickethier/vergo/experiments/tour/artifact/logic"
	"github.com/nickethier/vergo/experiments/tour/artifact/proofpath"
)

type Calculus struct{}

var _ proofpath.Calculus = Calculus{}

const (
	Split byte = iota + 1
	Truth
	Reflexive
	Known
	Order
	NoWrap
)
const (
	Record         = 5
	MaxDepth       = 32
	MaxSteps       = 255
	MaxAssumptions = 128
)

// SplitAt chooses the outer condition first, then the first conditional
// comparison operand. Slot -1 denotes the full Boolean expression.
func SplitAt(s logic.Spec, root uint32, goal logic.Node) (id uint32, slot int, ok bool) {
	switch goal.Op {
	case logic.Ite:
		return root, -1, true
	case logic.Lt, logic.Le, logic.Eq:
		for i, a := range goal.Args {
			if s.Nodes[a].Op == logic.Ite {
				return a, i, true
			}
		}
	}
	return 0, 0, false
}

// Child replaces just the selected occurrence. The other occurrences
// and the shared obligation are unchanged.
func Child(s logic.Spec, goal logic.Node, slot int, arm uint32) (uint32, logic.Node) {
	if slot < 0 {
		return arm, s.Nodes[arm]
	}
	goal.Args = slices.Clone(goal.Args)
	goal.Args[slot] = arm
	return 0, goal
}

type fact struct {
	id       uint32
	positive bool
}

func assumptions(s logic.Spec) []fact {
	facts := make([]fact, len(s.Assumptions), len(s.Assumptions)+MaxDepth)
	for i, id := range s.Assumptions {
		facts[i] = fact{id, true}
	}
	return facts
}

func leaf(s logic.Spec, g logic.Node, h fact) byte {
	p := s.Nodes[h.id]
	if h.positive && g.Op == p.Op && g.Value == p.Value && slices.Equal(g.Args, p.Args) {
		return Known
	}
	if (g.Op != logic.Lt && g.Op != logic.Le) || (p.Op != logic.Lt && p.Op != logic.Le) {
		return 0
	}
	x, y := g.Args[0], g.Args[1]
	a, b := p.Args[0], p.Args[1]
	strict := p.Op == logic.Lt
	if !h.positive {
		a, b = b, a
		strict = !strict
	}
	if x == a && y == b && (strict || g.Op == logic.Le) {
		return Order
	}
	// For unsigned w-bit x, max-x is exact. Thus a <= max-x
	// entails x <= x+a with no modular wraparound.
	if g.Op == logic.Le && !strict && !s.Nodes[x].Sort.Signed() {
		sum, diff := s.Nodes[y], s.Nodes[b]
		if sum.Op == logic.Add && sum.Args[0] == x && sum.Args[1] == a &&
			diff.Op == logic.Sub && diff.Args[1] == x {
			max := s.Nodes[diff.Args[0]]
			if max.Op == logic.Const && max.Value == uint64(1)<<max.Sort.Bits()-1 {
				return NoWrap
			}
		}
	}
	return 0
}

func immediate(g logic.Node) byte {
	if g.Op == logic.Const && g.Value == 1 {
		return Truth
	}
	if (g.Op == logic.Le || g.Op == logic.Eq) && g.Args[0] == g.Args[1] {
		return Reflexive
	}
	return 0
}

func (Calculus) Search(ctx context.Context, o *logic.Obligation) (proofpath.Result, error) {
	if err := ctx.Err(); err != nil {
		return proofpath.Result{}, err
	}
	if o == nil {
		return proofpath.Result{}, proofpath.ErrInvalid
	}
	s := o.Spec()
	if len(s.Nodes) == 0 {
		return proofpath.Result{}, proofpath.ErrInvalid
	}
	if len(s.Assumptions) > MaxAssumptions {
		return proofpath.Result{}, proofpath.ErrUnsupported
	}
	var wire []byte
	emit := func(tag byte, v uint32) { wire = binary.BigEndian.AppendUint32(append(wire, tag), v) }
	var visit func(uint32, logic.Node, []fact, int) bool
	visit = func(root uint32, g logic.Node, path []fact, depth int) bool {
		if ctx.Err() != nil || depth > MaxDepth || len(wire) >= MaxSteps*Record {
			return false
		}
		if id, k, ok := SplitAt(s, root, g); ok {
			emit(Split, id)
			n := s.Nodes[id]
			for i, arm := range n.Args[1:] {
				r, child := Child(s, g, k, arm)
				if !visit(r, child, append(path, fact{n.Args[0], i == 0}), depth+1) {
					return false
				}
			}
			return true
		}
		if tag := immediate(g); tag != 0 {
			emit(tag, 0)
			return true
		}
		for i, h := range path {
			if tag := leaf(s, g, h); tag != 0 {
				emit(tag, uint32(i))
				return true
			}
		}
		return false
	}
	if !visit(s.Conclusion, s.Nodes[s.Conclusion], assumptions(s), 0) {
		return proofpath.Result{}, ctx.Err()
	}
	return proofpath.Result{Proof: wire}, nil
}

func (Calculus) Check(ctx context.Context, o *logic.Obligation, wire []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if o == nil || len(wire) == 0 || len(wire)%Record != 0 {
		return proofpath.ErrInvalid
	}
	if len(wire) > MaxSteps*Record {
		return logic.ErrLimit
	}
	s := o.Spec()
	if len(s.Nodes) == 0 {
		return proofpath.ErrInvalid
	}
	if len(s.Assumptions) > MaxAssumptions {
		return logic.ErrLimit
	}
	var visit func(uint32, logic.Node, []fact, int) error
	visit = func(root uint32, g logic.Node, path []fact, depth int) error {
		if err := ctx.Err(); err != nil {
			return err
		}
		if depth > MaxDepth {
			return logic.ErrLimit
		}
		if len(wire) < Record {
			return proofpath.ErrInvalid
		}
		tag, index := wire[0], binary.BigEndian.Uint32(wire[1:])
		wire = wire[Record:]
		if id, k, ok := SplitAt(s, root, g); ok {
			if tag != Split || index != id {
				return proofpath.ErrInvalid
			}
			n := s.Nodes[id]
			for i, arm := range n.Args[1:] {
				r, child := Child(s, g, k, arm)
				if err := visit(r, child, append(path, fact{n.Args[0], i == 0}), depth+1); err != nil {
					return err
				}
			}
			return nil
		}
		switch tag {
		case Truth, Reflexive:
			if index == 0 && tag == immediate(g) {
				return nil
			}
		case Known, Order, NoWrap:
			if index < uint32(len(path)) && tag == leaf(s, g, path[index]) {
				return nil
			}
		}
		return proofpath.ErrInvalid
	}
	if err := visit(s.Conclusion, s.Nodes[s.Conclusion], assumptions(s), 0); err != nil {
		return err
	}
	if len(wire) != 0 {
		return proofpath.ErrInvalid
	}
	return ctx.Err()
}
