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
	if len(wire) < certfmt.HeaderSize || string(wire[:version]) != certfmt.Domain || be.Uint32(wire[version:]) != certfmt.Version {
		return nil, fmt.Errorf("%w: certificate header", ErrReplay)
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
		if p.Tag == certfmt.Trans || p.Tag == certfmt.EqTrue {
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
