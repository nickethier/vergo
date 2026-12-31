package certificate_test

import (
	"context"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"testing"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/logic"
)

// A near-maximum length proof with exponentially many paths through its
// premise DAG. Each transitivity step reuses the same fact twice.
func chain(o *logic.Obligation, count uint32) []byte {
	b := header(o, count)
	b = append(b, step(format.Refl, 0)...)
	for i := uint32(1); i < count-3; i++ {
		b = append(b, format.Trans)
		b = binary.BigEndian.AppendUint32(b, i-1)
		b = binary.BigEndian.AppendUint32(b, i-1)
	}
	b = append(b, step(format.Cancel, 3)...)
	b = append(b, step(format.Trans, count-3, count-4)...)
	return append(b, step(format.EqTrue, 4, count-2)...)
}

// Cancel at a known poll instead of relying on scheduling or a timer.
type stopAfter struct {
	context.Context
	cancel context.CancelFunc
	polls  int
}

func (c *stopAfter) Err() error {
	c.polls--
	if c.polls == 0 {
		c.cancel()
	}
	return c.Context.Err()
}

func TestLimits(t *testing.T) {
	o := goal(t, inverse(logic.BV8))
	b := chain(o, format.MaxSteps)
	check(t, t.Context(), o, b, nil)
	check(t, t.Context(), o, chain(o, format.MaxSteps+1), logic.ErrLimit)
	for _, n := range []int{1, 100, format.MaxSteps + 2, 2*format.MaxSteps + 1} {
		ctx, cancel := context.WithCancel(t.Context())
		check(t, &stopAfter{ctx, cancel, n}, o, b, context.Canceled)
		cancel()
	}
}

func FuzzCheck(f *testing.F) {
	o := goal(f, inverse(logic.BV8))
	// RuleOverflow is false at (1,255). A mutated proof must never pass,
	// even with the ID replaced by the expected value.
	s := inverse(logic.BV8)
	s.Nodes = s.Nodes[:4]
	s.Nodes[3] = logic.Node{Op: logic.Le, Sort: logic.Bool, Args: []uint32{0, 2}}
	s.Conclusion = 3
	overflow := goal(f, s)
	if ok, err := overflow.Eval([]uint64{1, 255}); err != nil || ok {
		f.Fatal("missing counterexample")
	}
	s = inverse(logic.BV8)
	s.Nodes[3].Args[1] = 0 // (x+y)-x == x fails for distinct inputs.
	wrongOperand := goal(f, s)
	f.Add(proof(o, step(format.Cancel, 3), step(format.EqTrue, 4, 0)))
	f.Add(chain(o, 6))
	f.Add(proof(o, step(format.Assume, 0)))
	f.Add([]byte{})
	f.Fuzz(func(t *testing.T, b []byte) {
		got, err := certificate.Check(t.Context(), o, b)
		if err == nil {
			if got.ObligationID != o.ID() || got.ArtifactDigest != sha256.Sum256(b) {
				t.Fatal("unbound result")
			}
		} else if got != (certificate.Result{}) || !(errors.Is(err, certificate.ErrInvalid) || errors.Is(err, logic.ErrLimit)) {
			t.Fatalf("unexpected failure: %+v %v", got, err)
		}
		if len(b) >= format.HeaderSize && len(b) <= format.MaxBytes {
			for _, falseGoal := range []*logic.Obligation{overflow, wrongOperand} {
				rebound := append(header(falseGoal, 0)[:format.HeaderSize-4], b[format.HeaderSize-4:]...)
				if _, err := certificate.Check(t.Context(), falseGoal, rebound); err == nil {
					t.Fatalf("accepted false goal %x", falseGoal.ID())
				}
			}
		}
	})
}

func BenchmarkCheck(b *testing.B) {
	o := goal(b, inverse(logic.BV8))
	for _, tc := range []struct {
		name string
		wire []byte
	}{
		{"inverse", proof(o, step(format.Cancel, 3), step(format.EqTrue, 4, 0))},
		{"max", chain(o, format.MaxSteps)},
	} {
		b.Run(tc.name, func(b *testing.B) {
			b.ReportAllocs()
			ctx := b.Context()
			for b.Loop() {
				if _, err := certificate.Check(ctx, o, tc.wire); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
