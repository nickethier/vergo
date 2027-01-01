package leanengine

import (
	"context"
	"encoding/binary"
	"fmt"

	certfmt "github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/logic"
)

// decodeReplay reads the producer's bytes independently of the native
// checker. Never accept a producer-supplied fact or skip a redundant step.
func decodeReplay(ctx context.Context, o *logic.Obligation, wire []byte) ([]replayStep, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if len(wire) > certfmt.MaxBytes {
		return nil, logic.ErrLimit
	}
	const version = len(certfmt.Domain)
	const id = version + 4
	const count = id + len(logic.ID{})
	be := binary.BigEndian
	if len(wire) < certfmt.HeaderSize || string(wire[:version]) != certfmt.Domain {
		return nil, fmt.Errorf("%w: certificate header", ErrReplay)
	}
	v := be.Uint32(wire[version:])
	if v != certfmt.Version && v != certfmt.ExtendedVersion {
		return nil, fmt.Errorf("%w: certificate version", ErrReplay)
	}
	if o == nil || logic.ID(wire[id:count]) != o.ID() {
		return nil, fmt.Errorf("%w: wrong obligation", ErrReplay)
	}
	n := be.Uint32(wire[count:])
	if n > certfmt.MaxSteps {
		return nil, logic.ErrLimit
	}
	body := wire[certfmt.HeaderSize:]
	if n == 0 || len(body) < 5*int(n) || len(body) > 9*int(n) {
		return nil, fmt.Errorf("%w: inconsistent length", ErrReplay)
	}
	s := o.Spec()
	if len(s.Nodes) == 0 {
		return nil, fmt.Errorf("%w: missing goal", ErrReplay)
	}
	var extended bool
	steps := make([]replayStep, n)
	for i := range steps {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		if len(body) < 5 {
			return nil, fmt.Errorf("%w: truncated step %d", ErrReplay, i)
		}
		p := &steps[i]
		p.Tag, p.A = body[0], be.Uint32(body[1:])
		body = body[5:]
		if p.Tag >= certfmt.Identity {
			extended = true
		}
		switch p.Tag {
		case certfmt.Trans, certfmt.EqTrue, certfmt.Congr, certfmt.Fold:
			if len(body) < 4 {
				return nil, fmt.Errorf("%w: truncated operand at step %d", ErrReplay, i)
			}
			p.B = be.Uint32(body)
			body = body[4:]
		}
		if !p.reconstruct(s, steps[:i]) {
			return nil, fmt.Errorf("%w: rule %d at step %d", ErrReplay, p.Tag, i)
		}
	}
	if extended != (v == certfmt.ExtendedVersion) {
		return nil, fmt.Errorf("%w: inconsistent certificate version", ErrReplay)
	}
	if len(body) != 0 {
		return nil, fmt.Errorf("%w: trailing bytes", ErrReplay)
	}
	last := steps[n-1]
	if !last.Holds || last.Left != s.Conclusion {
		return nil, fmt.Errorf("%w: wrong final fact", ErrReplay)
	}
	// Premises always precede their users. In reverse order all users have
	// already been visited, so reachability is definitive at each step.
	live := make([]bool, n)
	live[n-1] = true
	for i := len(steps) - 1; i >= 0; i-- {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		if !live[i] {
			return nil, fmt.Errorf("%w: unused step %d", ErrReplay, i)
		}
		p := steps[i]
		switch p.Tag {
		case certfmt.Congr:
			live[i-1] = true
		case certfmt.Symm:
			live[p.A] = true
		case certfmt.Trans:
			live[p.A], live[p.B] = true, true
		case certfmt.EqTrue:
			live[p.B] = true
		}
	}
	return steps, nil
}

// L1 guarantees the sorts, arities and child indices of the expected DAG.
// Check every reference from the certificate against this DAG or the
// strictly earlier equality facts of this derivation.
func (p *replayStep) reconstruct(s logic.Spec, prior []replayStep) bool {
	a, b := p.A, p.B
	eq := func(i uint32) bool { return i < uint32(len(prior)) && !prior[i].Holds }
	nodes := s.Nodes
	switch p.Tag {
	case certfmt.Assume:
		if a >= uint32(len(s.Assumptions)) {
			return false
		}
		p.Holds, p.Left = true, s.Assumptions[a]
	case certfmt.Refl:
		if a >= uint32(len(nodes)) {
			return false
		}
		p.Left, p.Right = a, a
	case certfmt.Symm:
		if !eq(a) {
			return false
		}
		p.Left, p.Right = prior[a].Right, prior[a].Left
	case certfmt.Trans:
		if !eq(a) || !eq(b) || prior[a].Right != prior[b].Left {
			return false
		}
		p.Left, p.Right = prior[a].Left, prior[b].Right
	case certfmt.DoubleNot:
		if a >= uint32(len(nodes)) || nodes[a].Op != logic.Not {
			return false
		}
		inner := nodes[nodes[a].Args[0]]
		if inner.Op != logic.Not {
			return false
		}
		p.Left, p.Right = a, inner.Args[0]
	case certfmt.Cancel:
		if a >= uint32(len(nodes)) || nodes[a].Op != logic.Sub {
			return false
		}
		args := nodes[a].Args
		sum := nodes[args[0]]
		if sum.Op != logic.Add || sum.Args[1] != args[1] {
			return false
		}
		p.Left, p.Right = a, sum.Args[0]
	case certfmt.Identity:
		if a >= uint32(len(nodes)) {
			return false
		}
		n := nodes[a]
		if n.Op != logic.Add && n.Op != logic.Sub {
			return false
		}
		zero := func(i uint32) bool { return nodes[i].Op == logic.Const && nodes[i].Value == 0 }
		switch {
		case zero(n.Args[1]):
			p.Left, p.Right = a, n.Args[0]
		case n.Op == logic.Add && zero(n.Args[0]):
			p.Left, p.Right = a, n.Args[1]
		default:
			return false
		}
	case certfmt.Fold:
		if a >= uint32(len(nodes)) || b >= uint32(len(nodes)) || !literalFold(nodes, nodes[a], nodes[b]) {
			return false
		}
		p.Left, p.Right = a, b
	case certfmt.HypEq:
		if a >= uint32(len(s.Assumptions)) {
			return false
		}
		h := nodes[s.Assumptions[a]]
		if h.Op != logic.Eq {
			return false
		}
		p.Left, p.Right = h.Args[0], h.Args[1]
	case certfmt.Congr:
		if a >= uint32(len(nodes)) || b >= uint32(len(nodes)) || len(prior) == 0 {
			return false
		}
		x, y := nodes[a], nodes[b]
		h := prior[len(prior)-1]
		if h.Holds || x.Op != y.Op || x.Sort != y.Sort || x.Value != y.Value || len(x.Args) != len(y.Args) {
			return false
		}
		changed := 0
		for i, u := range x.Args {
			if u != y.Args[i] {
				if u != h.Left || y.Args[i] != h.Right {
					return false
				}
				changed++
			}
		}
		if changed != 1 {
			return false
		}
		p.Left, p.Right = a, b
	case certfmt.EqTrue:
		if a >= uint32(len(nodes)) || nodes[a].Op != logic.Eq || !eq(b) {
			return false
		}
		args := nodes[a].Args
		if args[0] != prior[b].Left || args[1] != prior[b].Right {
			return false
		}
		p.Holds, p.Left = true, a
	default:
		return false
	}
	return true
}

// Only a single v1 operation on immediate literals may reduce by
// definitional equality. Check every child, including the unselected arm.
func literalFold(nodes []logic.Node, n, result logic.Node) bool {
	if result.Op != logic.Const || n.Sort != result.Sort {
		return false
	}
	var args [3]uint64
	for i, j := range n.Args {
		child := nodes[j]
		if child.Op != logic.Const || (child.Sort != logic.Bool && child.Sort != logic.BV8 && child.Sort != logic.BV64) {
			return false
		}
		args[i] = child.Value
	}
	x, y := args[0], args[1]
	v := result.Value
	switch n.Op {
	case logic.Add, logic.Sub:
		sum := x + y
		if n.Op == logic.Sub {
			sum = x - y
		}
		if n.Sort == logic.BV8 {
			sum = uint64(uint8(sum))
		}
		return v == sum
	case logic.Eq:
		return (v == 1) == (x == y)
	case logic.Lt:
		return (v == 1) == (x < y)
	case logic.Le:
		return (v == 1) == (x <= y)
	case logic.Not:
		return v != x
	case logic.Ite:
		if x == 1 {
			return v == y
		}
		return v == args[2]
	}
	return false
}
