package bitproof

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/proofpath"
)

func goal(t testing.TB, s logic.Spec) *logic.Obligation {
	t.Helper()
	o, err := logic.New(s)
	if err != nil {
		t.Fatal(err)
	}
	return o
}

// (x ^ y) ^ y == x, or the false variant (x ^ y) ^ y == y.
func inverse(t testing.TB, sort logic.Sort, rhs uint32) *logic.Obligation {
	return goal(t, logic.Spec{Width: 64, Inputs: []logic.Sort{sort, sort}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: sort}, {Op: logic.Arg, Sort: sort, Value: 1},
		{Op: logic.BitXor, Sort: sort, Args: []uint32{0, 1}},
		{Op: logic.BitXor, Sort: sort, Args: []uint32{2, 1}},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{3, rhs}},
	}, Conclusion: 4})
}

func prove(t testing.TB, o *logic.Obligation) []byte {
	t.Helper()
	c := Calculus{}
	a, err := c.Search(t.Context(), o)
	if err != nil || a.Witness != nil || len(a.Proof) == 0 {
		t.Fatal("no proof", err, a.Witness)
	}
	if err := c.Check(t.Context(), o, a.Proof); err != nil {
		t.Fatal(err)
	}
	return a.Proof
}

func TestProof(t *testing.T) {
	for _, sort := range []logic.Sort{logic.BV8, logic.I8, logic.BV16, logic.I16, logic.BV32, logic.I32, logic.BV64, logic.I64} {
		o := inverse(t, sort, 0)
		b := prove(t, o)
		if !bytes.Equal(b, prove(t, o)) {
			t.Fatal("nondeterministic proof")
		}
		bad := inverse(t, sort, 1)
		a, err := (Calculus{}).Search(t.Context(), bad)
		if err != nil || a.Witness == nil || a.Proof != nil {
			t.Fatal(a, err)
		}
		if holds, err := bad.Eval(a.Witness); err != nil || holds {
			t.Fatal("bad witness")
		}
		rebound := bytes.Clone(b)
		id := bad.ID()
		copy(rebound, id[:])
		if !errors.Is((Calculus{}).Check(t.Context(), bad, rebound), proofpath.ErrInvalid) {
			t.Fatal("accepted substitution")
		}
	}
}

func TestAssumptions(t *testing.T) {
	// A single non-boundary model, then an inconsistent premise.
	s := logic.Spec{Width: 64, Inputs: []logic.Sort{logic.BV32}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.BV32}, {Op: logic.Const, Sort: logic.BV32, Value: 1234567},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{0, 1}},
		{Op: logic.Not, Sort: logic.Bool, Args: []uint32{2}},
	}, Conclusion: 3, Assumptions: []uint32{2}}
	a, err := (Calculus{}).Search(t.Context(), goal(t, s))
	if err != nil || len(a.Witness) != 1 || a.Witness[0] != 1234567 {
		t.Fatal(a, err)
	}
	s.Assumptions = append(s.Assumptions, 3)
	prove(t, goal(t, s))
	f := goal(t, logic.Spec{Width: 32, Nodes: []logic.Node{{Op: logic.Const, Sort: logic.Bool}}})
	a, err = (Calculus{}).Search(t.Context(), f)
	if err != nil || a.Witness == nil || len(a.Witness) != 0 || a.Proof != nil {
		t.Fatal(a, err)
	}
}

func TestCorruption(t *testing.T) {
	o := inverse(t, logic.BV8, 0)
	b := prove(t, o)
	reject := func(o *logic.Obligation, p []byte) {
		t.Helper()
		if !errors.Is((Calculus{}).Check(t.Context(), o, p), proofpath.ErrInvalid) {
			t.Fatal("accepted malformed proof", len(p))
		}
	}
	for i := range b {
		reject(o, b[:i])
		p := bytes.Clone(b)
		p[i] ^= 128
		reject(o, p)
	}
	reject(o, append(bytes.Clone(b), b[32:44]...))
	reject(o, append(bytes.Clone(b[:32]), b[44:]...))
	// An otherwise valid AND(x,y)=node3 has no consumer.
	tautology := goal(t, logic.Spec{Width: 64, Inputs: []logic.Sort{logic.Bool, logic.Bool}, Nodes: []logic.Node{{Op: logic.Const, Sort: logic.Bool, Value: 1}}})
	unused := prove(t, tautology)
	for _, v := range []uint32{2, 4, 6} {
		unused = binary.BigEndian.AppendUint32(unused, v)
	}
	reject(tautology, unused)
}

func TestLimits(t *testing.T) {
	c := Calculus{}
	o := inverse(t, logic.BV64, 0)
	b := prove(t, o)
	ctx, cancel := context.WithTimeout(t.Context(), -time.Second)
	defer cancel()
	if _, err := c.Search(ctx, o); !errors.Is(err, context.DeadlineExceeded) {
		t.Fatal(err)
	}
	if err := c.Check(ctx, o, b); !errors.Is(err, context.DeadlineExceeded) {
		t.Fatal(err)
	}
	if err := c.Check(t.Context(), o, make([]byte, proofpath.MaxPayload+1)); !errors.Is(err, logic.ErrLimit) {
		t.Fatal(err)
	}
	s := o.Spec()
	for range 7 {
		s.Inputs = append(s.Inputs, logic.BV64)
	}
	large := goal(t, s)
	if _, err := c.Search(t.Context(), large); !errors.Is(err, logic.ErrLimit) {
		t.Fatal(err)
	}
	id := large.ID()
	if err := c.Check(t.Context(), large, id[:]); !errors.Is(err, logic.ErrLimit) {
		t.Fatal(err)
	}
	if _, err := c.Search(t.Context(), nil); !errors.Is(err, proofpath.ErrInvalid) {
		t.Fatal(err)
	}
	// A future operation without a translation must not silently prove true.
	w := work{ctx: t.Context(), remaining: maxGates}
	_, err := (circuit{work: &w}).translate(logic.Spec{Nodes: []logic.Node{{Op: 255, Sort: logic.Bool}}}, nil)
	if !errors.Is(err, proofpath.ErrUnsupported) {
		t.Fatal(err)
	}
}

func BenchmarkCheck(b *testing.B) {
	for _, tc := range []struct {
		name string
		sort logic.Sort
	}{{"xor8", logic.BV8}, {"xor64", logic.BV64}} {
		b.Run(tc.name, func(b *testing.B) {
			o := inverse(b, tc.sort, 0)
			p := prove(b, o)
			for b.Loop() {
				if err := (Calculus{}).Check(b.Context(), o, p); err != nil {
					b.Fatal(err)
				}
			}
			b.ReportMetric(float64(len(p)), "bytes/proof")
		})
	}
}

// Negating the conclusion changes no AND records. Even a complete,
// correctly rebound stream for the resulting gates must not certify false.
func TestFalseRoot(t *testing.T) {
	o := inverse(t, logic.BV8, 0)
	b := prove(t, o)
	s := o.Spec()
	s.Nodes = append(s.Nodes, logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{s.Conclusion}})
	s.Conclusion = uint32(len(s.Nodes) - 1)
	opposite := goal(t, s)
	id := opposite.ID()
	copy(b, id[:])
	if err := (Calculus{}).Check(t.Context(), opposite, b); !errors.Is(err, proofpath.ErrInvalid) {
		t.Fatal(err)
	}
}

// Stress a small source expression whose propositional realization is
// exponentially larger. Never return partial bytes after hitting the cap.
func TestExpansionLimit(t *testing.T) {
	o := goal(t, logic.Spec{Width: 64, Inputs: []logic.Sort{logic.BV64, logic.BV64}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.BV64}, {Op: logic.Arg, Sort: logic.BV64, Value: 1},
		{Op: logic.Mul, Sort: logic.BV64, Args: []uint32{0, 1}},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{2, 0}},
	}, Conclusion: 3})
	result, err := (Calculus{}).Search(t.Context(), o)
	if !errors.Is(err, logic.ErrLimit) || result.Proof != nil || result.Witness != nil {
		t.Fatalf("err=%v bytes=%d witness=%v", err, len(result.Proof), result.Witness)
	}
}
