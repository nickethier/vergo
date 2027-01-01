package certificate_test

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"testing"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/logic"
)

func inverse(word logic.Sort) logic.Spec {
	return logic.Spec{
		Width: 64, Inputs: []logic.Sort{word, word},
		Nodes: []logic.Node{
			{Op: logic.Arg, Sort: word},
			{Op: logic.Arg, Sort: word, Value: 1},
			{Op: logic.Add, Sort: word, Args: []uint32{0, 1}},
			{Op: logic.Sub, Sort: word, Args: []uint32{2, 1}},
			{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{3, 0}},
		}, Conclusion: 4,
	}
}

func flip() logic.Spec {
	return logic.Spec{
		Width: 64, Inputs: []logic.Sort{logic.Bool},
		Nodes: []logic.Node{
			{Op: logic.Arg, Sort: logic.Bool},
			{Op: logic.Not, Sort: logic.Bool, Args: []uint32{0}},
			{Op: logic.Not, Sort: logic.Bool, Args: []uint32{1}},
			{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{2, 0}},
		}, Conclusion: 3,
	}
}

func goal(t testing.TB, s logic.Spec) *logic.Obligation {
	t.Helper()
	o, err := logic.New(s)
	if err != nil {
		t.Fatal(err)
	}
	return o
}

func step(tag byte, operands ...uint32) []byte {
	b := []byte{tag}
	for _, n := range operands {
		b = binary.BigEndian.AppendUint32(b, n)
	}
	return b
}

func header(o *logic.Obligation, count uint32) []byte {
	b := binary.BigEndian.AppendUint32([]byte(format.Domain), format.Version)
	id := o.ID()
	return binary.BigEndian.AppendUint32(append(b, id[:]...), count)
}

func proof(o *logic.Obligation, steps ...[]byte) []byte {
	b := header(o, uint32(len(steps)))
	for _, s := range steps {
		b = append(b, s...)
	}
	return b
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
	o := goal(t, inverse(logic.BV8))
	cancel := step(format.Cancel, 3)
	finish := step(format.EqTrue, 4, 0)
	vector, err := hex.DecodeString("766572676f2e636572746966696361746500000000010a6462fdad838986deb17bb32cbca4573f61d2f298342ea2d1b4783e3faf0447000000020600000003070000000400000000")
	if err != nil || !bytes.Equal(proof(o, cancel, finish), vector) {
		t.Fatal("v1 vector changed")
	}
	check(t, t.Context(), o, vector, nil)
	wide := goal(t, inverse(logic.BV64))
	check(t, t.Context(), wide, proof(wide, cancel, finish), nil)
	// Derive 3=0, 0=3, 3=3, 3=0, 0=0, 3=0. The first premise is shared.
	check(t, t.Context(), o, proof(o, cancel, step(format.Symm, 0), step(format.Trans, 0, 1),
		step(format.Trans, 2, 0), step(format.Refl, 0), step(format.Trans, 3, 4), step(format.EqTrue, 4, 5)), nil)
	f := goal(t, flip())
	check(t, t.Context(), f, proof(f, step(format.DoubleNot, 2), step(format.EqTrue, 3, 0)), nil)
	s := flip()
	s.Assumptions = []uint32{1, 3}
	h := goal(t, s)
	check(t, t.Context(), h, proof(h, step(format.Assume, 1)), nil)
}

func TestRuleMutations(t *testing.T) {
	o := goal(t, inverse(logic.BV8))
	f := goal(t, flip())
	s := flip()
	s.Assumptions = []uint32{1, 3}
	h := goal(t, s)
	s = inverse(logic.BV8)
	s.Nodes[3].Args[1] = 0 // (x+y)-x, still well-typed
	badCancel := goal(t, s)
	s = inverse(logic.BV8)
	s.Nodes[2].Op = logic.Sub
	badAdd := goal(t, s)
	s = inverse(logic.BV8)
	s.Nodes[4].Op = logic.Le
	badEq := goal(t, s)
	// The expected conclusion is x == y. A derivation of the honest
	// cancellation equality elsewhere in the same DAG is insufficient.
	s = inverse(logic.BV8)
	s.Assumptions = []uint32{4}
	s.Nodes = append(s.Nodes, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{0, 1}})
	s.Conclusion = 5
	wrongGoal := goal(t, s)
	s = flip()
	s.Nodes[3].Args[0] = 1 // !x == x
	oneNot := goal(t, s)

	cancel := step(format.Cancel, 3)
	finish := step(format.EqTrue, 4, 0)
	assume := step(format.Assume, 1)
	for _, tc := range []struct {
		name string
		o    *logic.Obligation
		b    []byte
	}{
		{"outside scope", o, proof(o, step(format.Assume, 0))},
		{"wrong hypothesis", h, proof(h, step(format.Assume, 0))},
		{"node as hypothesis", h, proof(h, step(format.Assume, 3))},
		{"holds as equality", h, proof(h, assume, step(format.Symm, 0))},
		{"refl out of range", o, proof(o, step(format.Refl, ^uint32(0)), finish)},
		{"equality as holds", o, proof(o, step(format.Refl, 4))},
		{"self reference", o, proof(o, step(format.Symm, 0), finish)},
		{"future premise", o, proof(o, step(format.Trans, 1, 1), cancel, finish)},
		{"mismatched middle", o, proof(o, cancel, step(format.Trans, 0, 0), step(format.EqTrue, 4, 1))},
		{"reversed order", o, proof(o, cancel, step(format.Refl, 0), step(format.Trans, 1, 0), step(format.EqTrue, 4, 2))},
		{"single negation", oneNot, proof(oneNot, step(format.DoubleNot, 1), step(format.EqTrue, 2, 0))},
		{"wrong doubleNot node", f, proof(f, step(format.DoubleNot, 0), step(format.EqTrue, 3, 0))},
		{"wrong subtrahend", badCancel, proof(badCancel, cancel, finish)},
		{"wrong add", badAdd, proof(badAdd, cancel, finish)},
		{"wrong sub", o, proof(o, step(format.Cancel, 2), finish)},
		{"wrong equality", o, proof(o, step(format.Refl, 0), finish)},
		{"wrong orientation", o, proof(o, cancel, step(format.Symm, 0), step(format.EqTrue, 4, 1))},
		{"comparison as eq", badEq, proof(badEq, cancel, finish)},
		{"wrong final node", wrongGoal, proof(wrongGoal, cancel, finish)},
		{"unused subproof", o, proof(o, cancel, step(format.Symm, 0), cancel, step(format.EqTrue, 4, 2))},
		{"unknown tag", o, proof(o, step(255, 3), finish)},
	} {
		t.Run(tc.name, func(t *testing.T) { check(t, t.Context(), tc.o, tc.b, certificate.ErrInvalid) })
	}
}

func TestExactContext(t *testing.T) {
	o := goal(t, inverse(logic.BV8))
	b := proof(o, step(format.Cancel, 3), step(format.EqTrue, 4, 0))
	width, dep, hyp := o.Spec(), o.Spec(), o.Spec()
	width.Width = 32
	dep.Dependencies = []logic.ID{{1}}
	hyp.Assumptions = []uint32{4}
	for _, s := range []logic.Spec{width, dep, hyp, inverse(logic.BV64), flip()} {
		check(t, t.Context(), goal(t, s), b, certificate.ErrInvalid)
	}
	// Rebinding an assumption proof to an empty context cannot import it.
	assumed := goal(t, hyp)
	a := proof(assumed, step(format.Assume, 0))
	check(t, t.Context(), assumed, a, nil)
	check(t, t.Context(), o, a, certificate.ErrInvalid)
	check(t, t.Context(), o, proof(o, step(format.Assume, 0)), certificate.ErrInvalid)
	dependent := goal(t, dep)
	check(t, t.Context(), dependent, proof(dependent, step(format.Assume, 0)), certificate.ErrInvalid)
	check(t, t.Context(), dependent, proof(dependent, step(format.Cancel, 3), step(format.EqTrue, 4, 0)), nil)
	check(t, t.Context(), nil, b, certificate.ErrInvalid)
	zero := new(logic.Obligation)
	check(t, t.Context(), zero, proof(zero, step(format.Assume, 0)), certificate.ErrInvalid)
}

func TestFraming(t *testing.T) {
	o := goal(t, inverse(logic.BV8))
	b := proof(o, step(format.Cancel, 3), step(format.EqTrue, 4, 0))
	for i := range b {
		check(t, t.Context(), o, b[:i], certificate.ErrInvalid)
	}
	for _, i := range []int{0, len(format.Domain) + 3, len(format.Domain) + 4, format.HeaderSize - 1} {
		m := bytes.Clone(b)
		m[i] ^= 1
		check(t, t.Context(), o, m, certificate.ErrInvalid)
	}
	check(t, t.Context(), o, append(b, 0), certificate.ErrInvalid)
	check(t, t.Context(), o, append(b, step(format.Refl, 0)...), certificate.ErrInvalid)
	check(t, t.Context(), o, header(o, 0), certificate.ErrInvalid)
	check(t, t.Context(), o, header(o, ^uint32(0)), logic.ErrLimit)
	check(t, t.Context(), o, make([]byte, format.MaxBytes+1), logic.ErrLimit)
	// An incomplete final step can still pass the minimum size check.
	check(t, t.Context(), o, proof(o, step(format.Cancel, 3), step(format.EqTrue, 4, 0), []byte{1}), certificate.ErrInvalid)
}
