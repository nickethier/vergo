package leanengine

import (
	"context"
	"errors"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/certificate"
	certfmt "github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/certificate/testcases"
	"github.com/nickethier/vergo/internal/logic"
)

func replayCases() []testcases.Case {
	return append(testcases.Cases(), testcases.ExtendedCases()...)
}

func TestDecodeReplay(t *testing.T) {
	for _, tc := range replayCases() {
		t.Run(tc.Name, func(t *testing.T) {
			steps, err := decodeReplay(t.Context(), tc.Goal, tc.Wire)
			if !tc.Valid {
				if steps != nil || !errors.Is(err, ErrReplay) {
					t.Fatalf("invalid proof: %v %v", steps, err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if tc.Name == "shared premises" {
				want := []replayStep{
					{Tag: certfmt.Cancel, A: 3, Left: 3},
					{Tag: certfmt.Symm, Right: 3},
					{Tag: certfmt.Trans, B: 1, Left: 3, Right: 3},
					{Tag: certfmt.Trans, A: 2, Left: 3},
					{Tag: certfmt.Refl},
					{Tag: certfmt.Trans, A: 3, B: 4, Left: 3},
					{Tag: certfmt.EqTrue, A: 4, B: 5, Holds: true, Left: 4},
				}
				if !slices.Equal(steps, want) {
					t.Fatalf("incorrect reconstruction: %+v", steps)
				}
			}
			for i := range tc.Wire {
				if got, e := decodeReplay(t.Context(), tc.Goal, tc.Wire[:i]); got != nil || !errors.Is(e, ErrReplay) {
					t.Fatalf("prefix %d: %v %v", i, got, e)
				}
			}
			if got, e := decodeReplay(t.Context(), tc.Goal, append(tc.Wire, 0)); got != nil || !errors.Is(e, ErrReplay) {
				t.Fatalf("trailing byte: %v %v", got, e)
			}
		})
	}
}

func TestDecodeReplayHeader(t *testing.T) {
	o, err := logic.New(testcases.Inverse(logic.BV8))
	if err != nil {
		t.Fatal(err)
	}
	wire := testcases.Chain(o, 6)
	for _, i := range []int{0, len(certfmt.Domain), certfmt.HeaderSize - 5} {
		bad := slices.Clone(wire)
		bad[i] ^= 1
		if got, e := decodeReplay(t.Context(), o, bad); got != nil || !errors.Is(e, ErrReplay) {
			t.Fatalf("changed byte %d: %v %v", i, got, e)
		}
	}
	empty := new(logic.Obligation)
	for _, tc := range []struct {
		goal  *logic.Obligation
		bytes []byte
	}{
		{nil, wire}, {empty, testcases.Chain(empty, 6)}, {o, testcases.Header(o, 0)},
	} {
		if got, e := decodeReplay(t.Context(), tc.goal, tc.bytes); got != nil || !errors.Is(e, ErrReplay) {
			t.Fatal(got, e)
		}
	}
}

// Interrupt either traversal at a deterministic poll.
type replayPoll struct {
	context.Context
	cancel    context.CancelFunc
	remaining int
}

func (c *replayPoll) Err() error {
	c.remaining--
	if c.remaining == 0 {
		c.cancel()
	}
	return c.Context.Err()
}

func TestDecodeReplayLimits(t *testing.T) {
	o, err := logic.New(testcases.Inverse(logic.BV8))
	if err != nil {
		t.Fatal(err)
	}
	wire := testcases.Chain(o, certfmt.MaxSteps)
	if got, e := decodeReplay(t.Context(), o, wire); e != nil || len(got) != certfmt.MaxSteps {
		t.Fatal(len(got), e)
	}
	for _, bad := range [][]byte{make([]byte, certfmt.MaxBytes+1), testcases.Header(o, certfmt.MaxSteps+1)} {
		if got, e := decodeReplay(t.Context(), o, bad); got != nil || !errors.Is(e, logic.ErrLimit) {
			t.Fatal(len(got), e)
		}
	}
	for _, n := range []int{1, 500, certfmt.MaxSteps + 500} {
		ctx, cancel := context.WithCancel(t.Context())
		got, e := decodeReplay(&replayPoll{ctx, cancel, n}, o, wire)
		cancel()
		if got != nil || !errors.Is(e, context.Canceled) {
			t.Fatal(n, len(got), e)
		}
	}
}

func FuzzDecodeReplay(f *testing.F) {
	cases := replayCases()
	for i, tc := range cases {
		f.Add(uint32(i), tc.Wire)
	}
	f.Fuzz(func(t *testing.T, index uint32, wire []byte) {
		goal := cases[index%uint32(len(cases))].Goal
		_, nativeErr := certificate.Check(t.Context(), goal, wire)
		steps, err := decodeReplay(t.Context(), goal, wire)
		switch {
		case nativeErr == nil:
			if err != nil || len(steps) == 0 {
				t.Fatalf("rejected native proof: %v", err)
			}
		case errors.Is(nativeErr, logic.ErrLimit):
			if steps != nil || !errors.Is(err, logic.ErrLimit) {
				t.Fatalf("resource disagreement: %v", err)
			}
		default:
			if steps != nil || !errors.Is(err, ErrReplay) {
				t.Fatalf("invalid proof: native %v, replay %v", nativeErr, err)
			}
		}
	})
}
