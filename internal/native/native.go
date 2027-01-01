// Package native searches for small scalar certificates and model witnesses.
// It never accepts plans, replays Go programs, or relaxes evidence policy.
package native

import (
	"context"
	"encoding/binary"
	"errors"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/proofpath"
)

// Format is the producer/cache namespace. The wire uses v1 for proofs
// containing only original rules, v2 for extended equalities v3 for branches and v4 for bit proofs.
const Format = "vergo.certificate/v4"

// Runner is stateless. Use engine.Execute to enforce the request deadline.
type Runner struct{}

func (Runner) Run(ctx context.Context, r engine.Request) engine.Attempt {
	if err := r.Validate(engine.Native); err != nil {
		return r.Reply(engine.Native, engine.Error, err.Error())
	}
	a := search(ctx, r)
	if a.Status == engine.Candidate {
		if _, err := certificate.Check(ctx, r.Goal, a.Artifact.Bytes); err != nil {
			return failure(r, err)
		}
	}
	return a
}

func failure(r engine.Request, err error) engine.Attempt {
	status := engine.Error
	switch {
	case errors.Is(err, context.Canceled):
		status = engine.Cancelled
	case errors.Is(err, context.DeadlineExceeded):
		status = engine.Timeout
	case errors.Is(err, logic.ErrLimit):
		status = engine.Unknown
	}
	a := r.Reply(engine.Native, status, err.Error())
	a.InvalidEvidence = errors.Is(err, certificate.ErrInvalid) || errors.Is(err, proofpath.ErrInvalid)
	return a
}

func search(ctx context.Context, r engine.Request) engine.Attempt {
	if err := ctx.Err(); err != nil {
		return failure(r, err)
	}
	s := r.Goal.Spec()
	a := r.Reply(engine.Native, engine.Candidate, "")
	p := proof{}
	ok, err := p.derive(ctx, s)
	if err != nil {
		return failure(r, err)
	}
	if !ok && s.Nodes[s.Conclusion].Op == logic.Eq {
		// Prefer existing v1 derivations byte for byte. Drop any unfinished
		// reductions before searching the extended equality graph.
		p = proof{}
		ok, err = p.extended(ctx, s)
		if err != nil {
			return failure(r, err)
		}
	}
	if ok {
		a.Artifact = &engine.Artifact{Format: Format, Bytes: p.encode(a.ObligationID)}
		return a
	}
	// Probe a fixed number of assignments, even for large signatures.
	// Eval checks every premise as part of the implication.
	xs := make([]uint64, len(s.Inputs))
	for pattern := range 4 {
		if err := ctx.Err(); err != nil {
			return failure(r, err)
		}
		for i, t := range s.Inputs {
			switch pattern {
			case 0:
				xs[i] = 0
			case 1:
				xs[i] = 1
			default:
				xs[i] = 1
				if i%2 == pattern%2 {
					if bits := t.Bits(); bits != 0 {
						xs[i] = uint64(1)<<bits - 1
					}
				}
			}
		}
		holds, err := r.Goal.Eval(xs)
		if err != nil {
			return failure(r, err)
		}
		if !holds {
			w := r.Reply(engine.Native, engine.Witness, "")
			w.Witness = &engine.Assignment{Inputs: xs}
			return w
		}
	}
	if s.Nodes[s.Conclusion].Op != logic.Eq {
		return additional(ctx, r, r.Reply(engine.Native, engine.Unsupported, "no applicable proof path"))
	}
	return additional(ctx, r, r.Reply(engine.Native, engine.Unknown, "no common reduction and no boundary witness"))
}

type proof struct {
	steps         []byte
	count         uint32
	usesExtension bool
}

func (p *proof) encode(id logic.ID) []byte {
	b := make([]byte, 0, format.HeaderSize+len(p.steps))
	b = append(b, format.Domain...)
	version := uint32(format.Version)
	if p.usesExtension {
		version = format.ExtendedVersion
	}
	b = binary.BigEndian.AppendUint32(b, version)
	b = append(b, id[:]...)
	b = binary.BigEndian.AppendUint32(b, p.count)
	return append(b, p.steps...)
}

func (p *proof) emit(tag byte, args ...uint32) uint32 {
	if tag >= format.Identity {
		p.usesExtension = true
	}
	i := p.count
	p.count++
	p.steps = append(p.steps, tag)
	for _, a := range args {
		p.steps = binary.BigEndian.AppendUint32(p.steps, a)
	}
	return i
}

type side struct {
	node    uint32
	step    uint32 // equality from the original node to this one
	reduced bool
}

func (p *proof) derive(ctx context.Context, s logic.Spec) (bool, error) {
	for i, h := range s.Assumptions {
		if h == s.Conclusion {
			p.emit(format.Assume, uint32(i))
			return true, nil
		}
	}
	goal := s.Nodes[s.Conclusion]
	if goal.Op != logic.Eq {
		return false, nil
	}
	left, right := side{node: goal.Args[0]}, side{node: goal.Args[1]}
	// Each node has at most one reduction and its target precedes it.
	// Reducing the larger index strictly decreases max(left,right), so
	// no pair can recur and neither side can skip a common ancestor.
	for left.node != right.node {
		if err := ctx.Err(); err != nil {
			return false, err
		}
		// At most two steps here and three more to join and conclude.
		if p.count+5 > format.MaxSteps {
			return false, logic.ErrLimit
		}
		x := &left
		if right.node > left.node {
			x = &right
		}
		tag, next := reduce(s.Nodes, x.node)
		if tag == 0 {
			return false, nil
		}
		edge := p.emit(tag, x.node)
		if x.reduced {
			edge = p.emit(format.Trans, x.step, edge)
		}
		*x = side{node: next, step: edge, reduced: true}
	}
	eq := left.step
	if right.reduced {
		eq = p.emit(format.Symm, right.step)
		if left.reduced {
			eq = p.emit(format.Trans, left.step, eq)
		}
	} else if !left.reduced {
		eq = p.emit(format.Refl, left.node)
	}
	p.emit(format.EqTrue, s.Conclusion, eq)
	return true, nil
}

func reduce(nodes []logic.Node, i uint32) (byte, uint32) {
	n := nodes[i]
	switch n.Op {
	case logic.Not:
		if inner := nodes[n.Args[0]]; inner.Op == logic.Not {
			return format.DoubleNot, inner.Args[0]
		}
	case logic.Sub:
		if add := nodes[n.Args[0]]; add.Op == logic.Add && add.Args[1] == n.Args[1] {
			return format.Cancel, add.Args[0]
		}
	}
	return 0, 0
}
