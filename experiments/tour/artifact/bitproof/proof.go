package bitproof

import (
	"context"
	"encoding/binary"

	"github.com/nickethier/vergo/experiments/tour/artifact/logic"
	"github.com/nickethier/vergo/experiments/tour/artifact/proofpath"
)

// Calculus implements version 4. After the expected goal ID, each 12-byte
// record proves AND(x,y)=z with three big-endian uint32 edges. Input
// variables are implicit. Each new decision node gets the next index.
type Calculus struct{}

var _ proofpath.Calculus = Calculus{}

type solver struct {
	*diagram
	*work
	memo  map[pair]edge
	proof []byte
}

func (s *solver) solve(p pair) edge {
	if !s.charge() {
		return 0
	}
	if z, ok := p.trivial(); ok {
		return z
	}
	if z, ok := s.memo[p]; ok {
		return z
	}
	v, a, b := s.split(p)
	low := s.solve(a)
	high := s.solve(b)
	if s.err != nil {
		return 0
	}
	if len(s.memo) >= maxRecords {
		s.err = logic.ErrLimit
		return 0
	}
	z := s.join(v, low, high)
	s.memo[p] = z
	be := binary.BigEndian
	s.proof = be.AppendUint32(s.proof, uint32(p.x))
	s.proof = be.AppendUint32(s.proof, uint32(p.y))
	s.proof = be.AppendUint32(s.proof, uint32(z))
	return z
}

func (Calculus) Search(ctx context.Context, o *logic.Obligation) (proofpath.Result, error) {
	var none proofpath.Result
	if err := ctx.Err(); err != nil {
		return none, err
	}
	if o == nil {
		return none, proofpath.ErrInvalid
	}
	spec := o.Spec()
	d, err := newDiagram(spec)
	if err != nil {
		return none, err
	}
	id := o.ID()
	s := solver{d, &work{ctx: ctx, remaining: maxGates}, make(map[pair]edge), id[:]}
	root, err := (circuit{s.work, s.solve}).translate(spec, d.inputs)
	if err != nil {
		return none, err
	}
	if root == 1 {
		return proofpath.Result{Proof: s.proof}, nil
	}
	witness := d.witness(root)
	// Only report an actual violation in the original implication semantics.
	valid, err := o.Eval(witness)
	if err != nil || valid {
		return none, proofpath.ErrInvalid
	}
	if err := ctx.Err(); err != nil {
		return none, err
	}
	return proofpath.Result{Witness: witness}, nil
}

type fact struct {
	result edge
	used   bool
}

// Check verifies local Shannon inferences in order. Every nontrivial
// cofactor must already be established. The final translation performs
// lookups only, so missing facts cannot be repaired by fresh search.
func (Calculus) Check(ctx context.Context, o *logic.Obligation, b []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if len(b) > proofpath.MaxPayload {
		return logic.ErrLimit
	}
	if o == nil || len(b) < len(logic.ID{}) || logic.ID(b[:len(logic.ID{})]) != o.ID() {
		return proofpath.ErrInvalid
	}
	b = b[len(logic.ID{}):]
	if len(b)%recordSize != 0 {
		return proofpath.ErrInvalid
	}
	spec := o.Spec()
	d, err := newDiagram(spec)
	if err != nil {
		return err
	}

	facts := make(map[pair]*fact, len(b)/recordSize)
	w := &work{ctx: ctx, remaining: maxGates}
	lookup := func(p pair) edge {
		if z, ok := p.trivial(); ok {
			return z
		}
		if f, ok := facts[p]; ok {
			f.used = true
			return f.result
		}
		w.err = proofpath.ErrInvalid
		return 0
	}
	be := binary.BigEndian
	for len(b) > 0 {
		if !w.charge() {
			return w.err
		}
		p := pair{edge(be.Uint32(b)), edge(be.Uint32(b[4:]))}
		result := edge(be.Uint32(b[8:]))
		b = b[recordSize:]
		if _, trivial := p.trivial(); trivial || p.x >= p.y || int(p.y>>1) >= len(d.nodes) || facts[p] != nil {
			return proofpath.ErrInvalid
		}
		v, a, c := d.split(p)
		low, high := lookup(a), lookup(c)
		if w.err != nil || d.join(v, low, high) != result {
			return proofpath.ErrInvalid
		}
		facts[p] = &fact{result: result}
	}
	root, err := (circuit{w, lookup}).translate(spec, d.inputs)
	if err != nil {
		return err
	}
	if root != 1 {
		return proofpath.ErrInvalid
	}
	// References are strictly backwards. An unreachable set would contain
	// at least one fact with no users (the last one in that set).
	for _, f := range facts {
		if !f.used {
			return proofpath.ErrInvalid
		}
	}
	return ctx.Err()
}
