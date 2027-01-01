package certificate_test

import (
	"context"
	"crypto/sha256"
	"errors"
	"testing"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/certificate/testcases"
	"github.com/nickethier/vergo/internal/logic"
)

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
	o := goal(t, testcases.Inverse(logic.BV8))
	b := testcases.Chain(o, format.MaxSteps)
	check(t, t.Context(), o, b, nil)
	check(t, t.Context(), o, testcases.Chain(o, format.MaxSteps+1), logic.ErrLimit)
	for _, n := range []int{1, 100, format.MaxSteps + 2, 2*format.MaxSteps + 1} {
		ctx, cancel := context.WithCancel(t.Context())
		check(t, &stopAfter{ctx, cancel, n}, o, b, context.Canceled)
		cancel()
	}
}

func FuzzCheck(f *testing.F) {
	o := goal(f, testcases.Inverse(logic.BV8))
	// RuleOverflow is false at (1,255). A mutated proof must never pass,
	// even with the ID replaced by the expected value.
	s := testcases.Inverse(logic.BV8)
	s.Nodes = s.Nodes[:4]
	s.Nodes[3] = logic.Node{Op: logic.Le, Sort: logic.Bool, Args: []uint32{0, 2}}
	s.Conclusion = 3
	overflow := goal(f, s)
	if ok, err := overflow.Eval([]uint64{1, 255}); err != nil || ok {
		f.Fatal("missing counterexample")
	}
	s = testcases.Inverse(logic.BV8)
	s.Nodes[3].Args[1] = 0 // (x+y)-x == x fails for distinct inputs.
	wrongOperand := goal(f, s)
	f.Add(testcases.Proof(o, testcases.Step(format.Cancel, 3), testcases.Step(format.EqTrue, 4, 0)))
	f.Add(testcases.Chain(o, 6))
	f.Add(testcases.Proof(o, testcases.Step(format.Assume, 0)))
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
				rebound := append(testcases.Header(falseGoal, 0)[:format.HeaderSize-4], b[format.HeaderSize-4:]...)
				if _, err := certificate.Check(t.Context(), falseGoal, rebound); err == nil {
					t.Fatalf("accepted false goal %x", falseGoal.ID())
				}
			}
		}
	})
}

func BenchmarkCheck(b *testing.B) {
	o := goal(b, testcases.Inverse(logic.BV8))
	for _, tc := range []struct {
		name string
		wire []byte
	}{
		{"inverse", testcases.Proof(o, testcases.Step(format.Cancel, 3), testcases.Step(format.EqTrue, 4, 0))},
		{"max", testcases.Chain(o, format.MaxSteps)},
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
