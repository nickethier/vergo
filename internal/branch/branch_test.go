package branch

import (
	"bytes"
	"context"
	"errors"
	"testing"

	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/proofpath"
)

func makeGoal(t testing.TB, s logic.Spec) *logic.Obligation {
	t.Helper()
	o, e := logic.New(s)
	if e != nil {
		t.Fatal(e)
	}
	return o
}

// x < y implies x <= y on the true path. The other path must instead
// prove y <= x. Reusing a fact across the split makes this false.
func ordered(t testing.TB, w logic.Sort, leak bool) *logic.Obligation {
	f := []uint32{1, 0}
	if leak {
		f = []uint32{0, 1}
	}
	return makeGoal(t, logic.Spec{Width: 64, Inputs: []logic.Sort{w, w}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: w}, {Op: logic.Arg, Sort: w, Value: 1},
		{Op: logic.Lt, Sort: logic.Bool, Args: []uint32{0, 1}},
		{Op: logic.Le, Sort: logic.Bool, Args: []uint32{0, 1}},
		{Op: logic.Le, Sort: logic.Bool, Args: f},
		{Op: logic.Ite, Sort: logic.Bool, Args: []uint32{2, 3, 4}},
	}, Conclusion: 5})
}

func TestOrder(t *testing.T) {
	c := Calculus{}
	ctx := t.Context()
	for _, w := range []logic.Sort{logic.I8, logic.BV8, logic.I16, logic.BV16, logic.I32, logic.BV32, logic.I64, logic.BV64} {
		goal, bad := ordered(t, w, false), ordered(t, w, true)
		a, e := c.Search(ctx, goal)
		if e != nil || len(a.Proof) != 3*Record || c.Check(ctx, goal, a.Proof) != nil {
			t.Fatal(w, a, e)
		}
		if got, e := c.Search(ctx, bad); e != nil || got.Proof != nil || !errors.Is(c.Check(ctx, bad, a.Proof), proofpath.ErrInvalid) {
			t.Fatal("sibling fact leaked", w)
		}
		if w.Bits() == 8 {
			for x := range uint64(256) {
				for y := range uint64(256) {
					if ok, e := goal.Eval([]uint64{x, y}); e != nil || !ok {
						t.Fatal(w, x, y, e)
					}
				}
			}
		}
		for i := range a.Proof {
			wire := bytes.Clone(a.Proof)
			wire[i] ^= 0xff
			if c.Check(ctx, goal, wire) == nil || c.Check(ctx, goal, a.Proof[:i]) == nil {
				t.Fatalf("invalid byte %d", i)
			}
		}
		if c.Check(ctx, goal, append(a.Proof, a.Proof...)) == nil {
			t.Fatal("trailing proof")
		}
	}
}

func guarded(t testing.TB, w logic.Sort, limit uint64, guard bool) *logic.Obligation {
	s := logic.Spec{Width: 64, Inputs: []logic.Sort{w, w}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: w}, {Op: logic.Arg, Sort: w, Value: 1},
		{Op: logic.Const, Sort: w, Value: limit},
		{Op: logic.Sub, Sort: w, Args: []uint32{2, 0}},
		{Op: logic.Le, Sort: logic.Bool, Args: []uint32{1, 3}},
		{Op: logic.Add, Sort: w, Args: []uint32{0, 1}},
		{Op: logic.Le, Sort: logic.Bool, Args: []uint32{0, 5}},
	}, Conclusion: 6}
	if guard {
		s.Assumptions = []uint32{4}
	}
	return makeGoal(t, s)
}

func TestGuard(t *testing.T) {
	c := Calculus{}
	ctx := t.Context()
	o := guarded(t, logic.BV8, 255, true)
	a, e := c.Search(ctx, o)
	if e != nil || !bytes.Equal(a.Proof, []byte{NoWrap, 0, 0, 0, 0}) || c.Check(ctx, o, a.Proof) != nil {
		t.Fatal(a, e)
	}
	for _, bad := range []*logic.Obligation{guarded(t, logic.BV8, 254, true), guarded(t, logic.BV8, 255, false), guarded(t, logic.I8, 255, true)} {
		r, e := c.Search(ctx, bad)
		if e != nil || r.Proof != nil || !errors.Is(c.Check(ctx, bad, a.Proof), proofpath.ErrInvalid) {
			t.Fatal("invalid guard", r, e)
		}
	}
	if ok, e := guarded(t, logic.BV8, 255, false).Eval([]uint64{255, 1}); e != nil || ok {
		t.Fatal("lost overflow witness")
	}
	stop, cancel := context.WithCancel(ctx)
	cancel()
	if _, e := c.Search(stop, o); !errors.Is(e, context.Canceled) || !errors.Is(c.Check(stop, o, a.Proof), context.Canceled) {
		t.Fatal("ignored cancellation")
	}
	if e := c.Check(ctx, o, bytes.Repeat(a.Proof, MaxSteps+1)); !errors.Is(e, logic.ErrLimit) {
		t.Fatal("ignored size limit")
	}
}

func BenchmarkBranches(b *testing.B) {
	c := Calculus{}
	for name, o := range map[string]*logic.Obligation{"order": ordered(b, logic.I64, false), "guard": guarded(b, logic.BV8, 255, true)} {
		a, e := c.Search(b.Context(), o)
		if e != nil || len(a.Proof) == 0 {
			b.Fatal(e)
		}
		b.Run(name+"/search", func(b *testing.B) {
			for b.Loop() {
				if r, e := c.Search(b.Context(), o); e != nil || r.Proof == nil {
					b.Fatal(e)
				}
			}
		})
		b.Run(name+"/check", func(b *testing.B) {
			for b.Loop() {
				if e := c.Check(b.Context(), o, a.Proof); e != nil {
					b.Fatal(e)
				}
			}
		})
	}
}

func TestSplitBounds(t *testing.T) {
	// Even a small DAG can expand exponentially. Search must return no
	// partial tree when the record budget is exhausted.
	c := Calculus{}
	ctx := t.Context()
	s := logic.Spec{Width: 64, Inputs: []logic.Sort{logic.Bool}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.Bool}, {Op: logic.Const, Sort: logic.Bool, Value: 1},
	}, Conclusion: 1}
	for depth := 1; depth <= 8; depth++ {
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Ite, Sort: logic.Bool, Args: []uint32{0, s.Conclusion, s.Conclusion}})
		s.Conclusion++
		o := makeGoal(t, s)
		a, e := c.Search(ctx, o)
		if e != nil || (depth == 8) != (a.Proof == nil) {
			t.Fatal(depth, len(a.Proof), e)
		}
		if depth < 8 && c.Check(ctx, o, a.Proof) != nil {
			t.Fatal(depth)
		}
	}
	// A depth limit is independent of the node budget.
	s.Nodes = s.Nodes[:2]
	s.Conclusion = 1
	for depth := 1; depth <= MaxDepth+1; depth++ {
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Ite, Sort: logic.Bool, Args: []uint32{0, s.Conclusion, 1}})
		s.Conclusion++
		o := makeGoal(t, s)
		a, e := c.Search(ctx, o)
		if e != nil || (depth > MaxDepth) != (a.Proof == nil) {
			t.Fatal(depth, len(a.Proof), e)
		}
		if depth <= MaxDepth && c.Check(ctx, o, a.Proof) != nil {
			t.Fatal(depth)
		}
	}
}
