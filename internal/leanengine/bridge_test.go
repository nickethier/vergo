package leanengine

import (
	"context"
	"errors"
	"os"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// Remaining(limit,used) requires used <= limit and returns limit-used.
// At this site the caller's argument order is reversed. The pre-call
// guard is a caller fact and must not be an extra callee assumption.
func quotaBridge(t *testing.T) mc.Bridge {
	t.Helper()
	mk := func(n int, nodes []logic.Node, guards ...uint32) *logic.Obligation {
		inputs := make([]logic.Sort, n)
		for i := range inputs {
			inputs[i] = logic.BV64
		}
		o, err := logic.New(logic.Spec{Width: 64, Inputs: inputs, Nodes: nodes, Assumptions: guards, Conclusion: uint32(len(nodes) - 1)})
		if err != nil {
			t.Fatal(err)
		}
		return o
	}
	arg := func(i uint64) logic.Node { return logic.Node{Op: logic.Arg, Sort: logic.BV64, Value: i} }
	le := logic.Node{Op: logic.Le, Sort: logic.Bool, Args: []uint32{1, 0}}
	eq := func(i, j uint32) logic.Node { return logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{i, j}} }
	sub := logic.Node{Op: logic.Sub, Sort: logic.BV64, Args: []uint32{0, 1}}
	pre := mk(2, []logic.Node{arg(0), arg(1), le})
	post := mk(3, []logic.Node{arg(0), arg(1), sub, arg(2), eq(3, 2)})
	target := mc.Target{Package: "quota", Name: "Remaining"}
	return mc.Bridge{
		Site: mc.Site{Callee: target}, Label: "post",
		Callee: mc.Declaration{Target: target, Clauses: []mc.Clause{
			{Kind: mc.Requires, Label: "pre", Predicate: pre},
			{Kind: mc.Ensures, Label: "post", Predicate: post},
		}},
		Arguments:    []*logic.Obligation{mk(3, []logic.Node{arg(1), arg(2), eq(0, 1)}), mk(3, []logic.Node{arg(0), arg(2), eq(0, 1)})},
		Requirements: []*logic.Obligation{mk(2, []logic.Node{arg(1), arg(0), le}, 2)},
		Fact:         mk(3, []logic.Node{arg(1), arg(0), le, sub, arg(2), eq(4, 3)}, 2),
	}
}

func TestBridgeBindings(t *testing.T) {
	b := quotaBridge(t)
	text, err := renderBridge(b)
	if err != nil || !strings.HasSuffix(text, "fun f himpl r0 x0 x1 h0 => himpl x1 x0 (r0 x0 x1 h0)") {
		t.Fatalf("%s: %v", text, err)
	}
	b.Label = "\n\tsorry"
	b.Callee.Clauses[1].Label = b.Label
	if got, err := renderBridge(b); err != nil || got != text {
		t.Fatalf("metadata reached Lean: %s, %v", got, err)
	}
	for _, change := range []func(*mc.Bridge){
		func(b *mc.Bridge) { b.Site.Callee.Name = "Other" },
		func(b *mc.Bridge) { b.Label = "pre" },
		func(b *mc.Bridge) { b.Arguments[0], b.Arguments[1] = b.Arguments[1], b.Arguments[0] },
		func(b *mc.Bridge) { b.Arguments[1] = b.Fact },
		func(b *mc.Bridge) { b.Fact = b.Callee.Clauses[1].Predicate },
		func(b *mc.Bridge) { b.Requirements = nil },
		func(b *mc.Bridge) { b.Requirements[0] = b.Callee.Clauses[0].Predicate },
		func(b *mc.Bridge) { b.Fact = nil },
	} {
		b := quotaBridge(t)
		change(&b)
		if _, err := renderBridge(b); err == nil {
			t.Fatalf("accepted malformed bridge %+v", b)
		}
	}
	vars := make([]string, 11)
	vars[1], vars[10] = "x10", "x1"
	if !exactInstance("(BEq.beq x1 x10)", "(BEq.beq x10 x1)", vars) {
		t.Fatal("variable prefix collision")
	}
}

func TestBridgeLean(t *testing.T) {
	if os.Getenv("VERGO_L3") == "" {
		t.Skip("set VERGO_L3=1 for Lean 4.22.0")
	}
	ctx, cancel := context.WithTimeout(t.Context(), 90*time.Second)
	defer cancel()
	a, err := New(ctx, Persistent)
	if err != nil {
		t.Fatal(err)
	}
	defer a.Close()
	b := quotaBridge(t)
	if err := a.CheckBridge(ctx, b); err != nil {
		t.Fatal(err)
	}
	text, err := renderBridge(b)
	if err != nil {
		t.Fatal(err)
	}
	// Bypass rendering only in this negative probe. Swapping theorem
	// arguments must make the explicit proof term ill-typed in Lean.
	wrong := strings.Replace(text, "=> himpl x1 x0", "=> himpl x0 x1", 1)
	if _, err := a.exchange(ctx, "bad-bridge", b.Fact.ID(), wrong); !errors.Is(err, errUnknown) {
		t.Fatalf("bad instantiation: %v", err)
	}
}
