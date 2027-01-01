package native

import (
	"errors"
	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/proofpath"
	"testing"
)

func TestBitRoute(t *testing.T) {
	o := goal(t, logic.Spec{Width: 64, Inputs: []logic.Sort{logic.BV8, logic.BV8}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.BV8}, {Op: logic.Arg, Sort: logic.BV8, Value: 1},
		{Op: logic.BitXor, Sort: logic.BV8, Args: []uint32{0, 1}},
		{Op: logic.BitXor, Sort: logic.BV8, Args: []uint32{2, 1}},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{3, 0}},
	}, Conclusion: 4})
	r := request("xor", o)
	a := exercise(t, r, engine.Candidate)
	b := a.Artifact.Bytes
	if v, _, err := proofpath.Unpack(o.ID(), b); err != nil || v != proofpath.Bits {
		t.Fatal(v, err)
	}
	b[len(b)-1] ^= 1
	if _, err := certificate.Check(t.Context(), o, b); !errors.Is(err, certificate.ErrInvalid) {
		t.Fatal(err)
	}
	r.Policy = engine.RequireReplay
	exercise(t, r, engine.Unknown)
}
