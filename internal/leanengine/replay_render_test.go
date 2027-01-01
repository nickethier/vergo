package leanengine

import (
	"context"
	"errors"
	"strings"
	"testing"

	certfmt "github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/certificate/testcases"
	"github.com/nickethier/vergo/internal/logic"
)

func TestReplayTerms(t *testing.T) {
	for _, tc := range replayCases() {
		if !tc.Valid {
			continue
		}
		steps, err := decodeReplay(t.Context(), tc.Goal, tc.Wire)
		if err != nil {
			t.Fatal(err)
		}
		artifact, err := renderReplay(t.Context(), tc.Goal, steps)
		if err != nil {
			t.Fatal(err)
		}
		independent, err := render(tc.Goal)
		target, proof, ok := strings.Cut(artifact, "\t")
		if err != nil || !ok || independent != target+"\t"+script ||
			strings.ContainsAny(proof, "\n\r\t") || strings.Contains(proof, "by ") ||
			strings.Count(proof, "have p") != len(steps) {
			t.Fatalf("%s: unexpected artifact %q", tc.Name, artifact)
		}
		if tc.Name == "substitute hypothesis" {
			if !strings.Contains(proof, "eq_of_beq h0;") || !strings.Contains(proof, "congrArg (fun z => (BitVec.sub z (BitVec.ofNat 64 1))) p0;") {
				t.Fatalf("lost substitution: %q", proof)
			}
		}
		if tc.Name == "shared premises" {
			for _, term := range []string{
				"BitVec.add_sub_cancel x0 x1;", "Eq.symm p0;", "Eq.trans p0 p1;",
				"Eq.trans p2 p0;", "Eq.refl x0;", "Eq.trans p3 p4;", "beq_of_eq p5; p6",
			} {
				if !strings.Contains(proof, term) {
					t.Fatalf("missing %q in %q", term, proof)
				}
			}
		}
	}
}

func TestReplayClosedGoal(t *testing.T) {
	s := logic.Spec{Width: 32, Nodes: []logic.Node{
		{Op: logic.Const, Sort: logic.Bool},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{0, 0}},
	}, Conclusion: 1}
	o, err := logic.New(s)
	if err != nil {
		t.Fatal(err)
	}
	steps := []replayStep{{Tag: certfmt.Refl}, {Tag: certfmt.EqTrue, A: 1, Left: 1, Holds: true}}
	got, err := renderReplay(t.Context(), o, steps)
	const prop = "Eq (BEq.beq Bool.false Bool.false) Bool.true"
	want := prop + "\thave p0 : Eq Bool.false Bool.false := Eq.refl Bool.false; have p1 : " + prop + " := beq_of_eq p0; p1"
	if err != nil || got != want {
		t.Fatal(got, err)
	}
}

func TestReplayRenderBounds(t *testing.T) {
	o, err := logic.New(testcases.Inverse(logic.BV8))
	if err != nil {
		t.Fatal(err)
	}
	for _, n := range []uint32{maxReplaySteps, maxReplaySteps + 1} {
		steps, err := decodeReplay(t.Context(), o, testcases.Chain(o, n))
		if err != nil {
			t.Fatal(err)
		}
		got, err := renderReplay(t.Context(), o, steps)
		if n == maxReplaySteps {
			if err != nil || strings.Count(got, "have p") != int(n) {
				t.Fatal(n, err)
			}
		} else if got != "" || !errors.Is(err, logic.ErrLimit) {
			t.Fatal(n, err)
		}
	}
	for _, steps := range [][]replayStep{nil, {{Tag: 255}}} {
		if got, err := renderReplay(t.Context(), o, steps); got != "" || !errors.Is(err, ErrReplay) {
			t.Fatal(got, err)
		}
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := renderReplay(ctx, o, nil); !errors.Is(err, context.Canceled) {
		t.Fatal(err)
	}

	// The proposition fits L3. Its repetition in intermediate step
	// annotations and proof terms exceeds the complete replay budget.
	s := logic.Spec{Width: 64, Inputs: []logic.Sort{logic.Bool}, Nodes: []logic.Node{{Op: logic.Arg, Sort: logic.Bool}}}
	for i := range uint32(12) {
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{i, i}})
		s.Conclusion = i + 1
	}
	o, err = logic.New(s)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := render(o); err != nil {
		t.Fatal(err)
	}
	wire := testcases.Proof(o, testcases.Step(certfmt.Refl, 11), testcases.Step(certfmt.Symm, 0), testcases.Step(certfmt.Symm, 1), testcases.Step(certfmt.EqTrue, 12, 2))
	steps, err := decodeReplay(t.Context(), o, wire)
	if err != nil {
		t.Fatal(err)
	}
	if got, err := renderReplay(t.Context(), o, steps); got != "" || !errors.Is(err, logic.ErrLimit) {
		t.Fatal(len(got), err)
	}
}

// Two interchangeable hypotheses still refer to different proof steps.
func TestReplayPreservesHypothesisIndex(t *testing.T) {
	o, err := logic.New(logic.Spec{Width: 64, Inputs: []logic.Sort{logic.Bool}, Nodes: []logic.Node{{Op: logic.Arg, Sort: logic.Bool}}, Assumptions: []uint32{0, 0}})
	if err != nil {
		t.Fatal(err)
	}
	for i, h := range []string{"h0", "h1"} {
		wire := testcases.Proof(o, testcases.Step(certfmt.Assume, uint32(i)))
		steps, err := decodeReplay(t.Context(), o, wire)
		if err != nil {
			t.Fatal(err)
		}
		got, err := renderReplay(t.Context(), o, steps)
		if err != nil || !strings.HasSuffix(got, "\tfun x0 h0 h1 => have p0 : Eq x0 Bool.true := "+h+"; p0") {
			t.Fatal(got, err)
		}
	}
}
