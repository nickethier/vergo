package certificate_test

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"testing"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/certificate/testcases"
	"github.com/nickethier/vergo/internal/logic"
)

func goal(t testing.TB, s logic.Spec) *logic.Obligation {
	t.Helper()
	o, err := logic.New(s)
	if err != nil {
		t.Fatal(err)
	}
	return o
}

func check(t testing.TB, ctx context.Context, o *logic.Obligation, b []byte, want error) {
	t.Helper()
	got, err := certificate.Check(ctx, o, b)
	if !errors.Is(err, want) {
		t.Fatalf("got %v, want %v", err, want)
	}
	var result certificate.Result
	if want == nil {
		result = certificate.Result{ObligationID: o.ID(), ArtifactDigest: sha256.Sum256(b)}
	}
	if got != result {
		t.Fatalf("got %+v, want %+v", got, result)
	}
}

func TestDerivations(t *testing.T) {
	o := goal(t, testcases.Inverse(logic.BV8))
	cancel := testcases.Step(format.Cancel, 3)
	finish := testcases.Step(format.EqTrue, 4, 0)
	vector, err := hex.DecodeString("766572676f2e636572746966696361746500000000010a6462fdad838986deb17bb32cbca4573f61d2f298342ea2d1b4783e3faf0447000000020600000003070000000400000000")
	if err != nil || !bytes.Equal(testcases.Proof(o, cancel, finish), vector) {
		t.Fatal("v1 vector changed")
	}
	check(t, t.Context(), o, vector, nil)
}

func TestCorpus(t *testing.T) {
	for _, tc := range append(testcases.Cases(), testcases.ExtendedCases()...) {
		t.Run(tc.Name, func(t *testing.T) {
			want := certificate.ErrInvalid
			if tc.Valid {
				want = nil
			}
			check(t, t.Context(), tc.Goal, tc.Wire, want)
		})
	}
}

func TestMissingGoal(t *testing.T) {
	o := goal(t, testcases.Inverse(logic.BV8))
	b := testcases.Proof(o, testcases.Step(format.Cancel, 3), testcases.Step(format.EqTrue, 4, 0))
	check(t, t.Context(), nil, b, certificate.ErrInvalid)
	zero := new(logic.Obligation)
	check(t, t.Context(), zero, testcases.Proof(zero, testcases.Step(format.Assume, 0)), certificate.ErrInvalid)
}

func TestFraming(t *testing.T) {
	o := goal(t, testcases.Inverse(logic.BV8))
	b := testcases.Proof(o, testcases.Step(format.Cancel, 3), testcases.Step(format.EqTrue, 4, 0))
	for i := range b {
		check(t, t.Context(), o, b[:i], certificate.ErrInvalid)
	}
	for _, i := range []int{0, len(format.Domain) + 3, len(format.Domain) + 4, format.HeaderSize - 1} {
		m := bytes.Clone(b)
		m[i] ^= 1
		check(t, t.Context(), o, m, certificate.ErrInvalid)
	}
	check(t, t.Context(), o, append(b, 0), certificate.ErrInvalid)
	check(t, t.Context(), o, append(b, testcases.Step(format.Refl, 0)...), certificate.ErrInvalid)
	check(t, t.Context(), o, testcases.Header(o, 0), certificate.ErrInvalid)
	check(t, t.Context(), o, testcases.Header(o, ^uint32(0)), logic.ErrLimit)
	check(t, t.Context(), o, make([]byte, format.MaxBytes+1), logic.ErrLimit)
	// An incomplete final step can still pass the minimum size check.
	check(t, t.Context(), o, testcases.Proof(o, testcases.Step(format.Cancel, 3), testcases.Step(format.EqTrue, 4, 0), []byte{1}), certificate.ErrInvalid)
}

// Rebinding a wrapping byte sum to a wider goal must fail even if the
// attacker replaces the embedded obligation ID with the correct new one.
func TestFoldWidth(t *testing.T) {
	s := logic.Spec{Width: 64, Nodes: []logic.Node{
		{Op: logic.Const, Sort: logic.BV8, Value: 255},
		{Op: logic.Const, Sort: logic.BV8, Value: 1},
		{Op: logic.Add, Sort: logic.BV8, Args: []uint32{0, 1}},
		{Op: logic.Const, Sort: logic.BV8},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{2, 3}},
	}, Conclusion: 4}
	folded := func(o *logic.Obligation) []byte {
		return testcases.ExtendedProof(o, testcases.Step(format.Fold, 2, 3), testcases.Step(format.EqTrue, 4, 0))
	}
	narrow := goal(t, s)
	check(t, t.Context(), narrow, folded(narrow), nil)
	for i := range 4 {
		s.Nodes[i].Sort = logic.BV64
	}
	wide := goal(t, s)
	check(t, t.Context(), wide, folded(wide), certificate.ErrInvalid)
}
