package modstate

import (
	"errors"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/structured"
)

func TestStorageWithdraw(t *testing.T) {
	t.Setenv("GOWORK", "off")
	p, err := core.Load("../../testdata/rules/shop", ".", "Account.Withdraw")
	if err != nil {
		t.Fatal(err)
	}
	check, err := ReceiverCheck(p, []string{"Balance"})
	if err != nil {
		t.Fatal(err)
	}
	if check.Version != StateVersion || check.Target.Receiver != "*example.com/shop.Account" || check.Target.Name != "Withdraw" || len(check.Required) != 3 {
		t.Fatalf("unexpected binding %+v", check)
	}
	if _, err := ReceiverCheck(p, []string{}); !errors.Is(err, structured.ErrUnsupported) {
		t.Fatalf("accepted unframed write: %v", err)
	}
	for _, mutate := range []func(*core.Program){
		func(q *core.Program) { q.Recursive = true },
		func(q *core.Program) { q.Unknown = []string{"dynamic"} },
		func(q *core.Program) { q.WritableReceiver = false },
	} {
		q := *p
		mutate(&q)
		if _, err := ReceiverCheck(&q, []string{"Balance"}); !errors.Is(err, structured.ErrUnsupported) {
			t.Fatalf("unsupported receiver accepted: %v", err)
		}
	}
	for _, c := range check.Required {
		if ok, err := c.Claim.Eval([]uint64{7, 8}); err != nil || !ok {
			t.Fatalf("%v: %v", c.Origin, err)
		}
	}
	balance := structured.Field(1, "Balance")
	alias := structured.Field(1, "Balance")
	terms := logic.Spec{Width: uint8(p.Bits), Inputs: []logic.Sort{logic.I64, logic.I64, logic.I64}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.I64, Value: 0}, // entry balance
		{Op: logic.Arg, Sort: logic.I64, Value: 1}, // fee
		{Op: logic.Arg, Sort: logic.I64, Value: 2}, // amount
		{Op: logic.Sub, Sort: logic.I64, Args: []uint32{0, 1}},
	}}
	initial := structured.Heap{{Fields: []string{"Balance"}, Values: []uint32{0}}}
	frame := []structured.Place{alias}
	s, err := NewStorage(p, terms, initial, frame)
	if err != nil {
		t.Fatal(err)
	}
	old, err := s.Old(balance)
	if err != nil || !s.Current(old, alias) {
		t.Fatal("missing original value")
	}
	initial[0].Values[0] = 1
	frame[0] = structured.Field(2, "Balance")
	post := structured.Heap{{Fields: []string{"Balance"}, Values: []uint32{3}}}
	fee, err := s.Step(post, []structured.Write{{Target: alias, Value: 3}})
	if err != nil {
		t.Fatal(err)
	}
	post[0].Values[0] = 0
	now, err := s.Read(balance)
	if err != nil || s.Current(old, balance) || now.Term() != 3 {
		t.Fatal("stale balance")
	}
	if before, err := s.Old(alias); err != nil || before != old || before.Term() != 0 {
		t.Fatal("changed Old snapshot")
	}
	// The pre-fee fact amount <= balance no longer authorizes the call.
	for _, v := range []struct {
		ref  Snapshot
		want bool
	}{{old, true}, {now, false}} {
		goal := terms
		goal.Nodes = append(slices.Clip(terms.Nodes), logic.Node{Op: logic.Le, Sort: logic.Bool, Args: []uint32{2, v.ref.Term()}})
		goal.Conclusion = uint32(len(terms.Nodes))
		o, err := logic.New(goal)
		if err != nil {
			t.Fatal(err)
		}
		if ok, err := o.Eval([]uint64{10, 3, 8}); err != nil || ok != v.want {
			t.Fatalf("affordability %v %v", ok, err)
		}
	}
	if len(fee.Required) != 1 {
		t.Fatal("missing fee transition")
	}
	out, err := core.Eval(p, []core.Value{{Fields: []core.Value{{Word: 7}}}, {Word: 8}})
	if err != nil || len(out) != 2 || out[0].Word != 1 || out[1].Fields[0].Word != 7 {
		t.Fatalf("Withdraw after fee: %+v, %v", out, err)
	}
	testOverlappingWindows(t, p)
}

func testOverlappingWindows(t *testing.T, p *core.Program) {
	terms := logic.Spec{Width: uint8(p.Bits), Nodes: []logic.Node{{Op: logic.Const, Sort: logic.I64}, {Op: logic.Const, Sort: logic.I64, Value: 9}}}
	heap := structured.Heap{{Fields: []string{"Balance"}, Values: []uint32{0}}, {Values: []uint32{0, 1, 0, 0}}}
	left := structured.View{Object: 2, Len: 2, Cap: 4}
	right := structured.View{Object: 2, Offset: 1, Len: 2, Cap: 3}
	a, b, c := structured.Element(left, 1), structured.Element(right, 0), structured.Element(left, 0)
	s, err := NewStorage(p, terms, heap, []structured.Place{a})
	if err != nil {
		t.Fatal(err)
	}
	initial, _ := s.Read(a)
	first, _ := s.Read(c)
	if !s.Current(initial, b) || s.Current(initial, c) {
		t.Fatal("incorrect physical identity")
	}
	if _, err := s.Step(heap, []structured.Write{{Target: c, Value: 0}}); !errors.Is(err, structured.ErrUnsupported) || !s.Current(initial, a) {
		t.Fatalf("outside frame: %v", err)
	}
	if _, err := s.Step(heap, []structured.Write{{Target: a, Value: 1}, {Target: b, Value: 1}}); !errors.Is(err, structured.ErrUnsupported) {
		t.Fatal("duplicate alias accepted")
	}
	copyOfHandle := *s
	same, err := copyOfHandle.Step(heap, []structured.Write{{Target: b, Value: 1}})
	if err != nil || s.Current(initial, a) || !s.Current(first, c) || len(same.Required) != 5 {
		t.Fatalf("same-value write: %+v %v", same, err)
	}
	current, _ := s.Read(a)
	heap[1].Values[1] = 0
	modified, err := s.Step(heap, []structured.Write{{Target: a, Value: 0}})
	if err != nil || s.Current(current, b) || modified.Source == same.Source || len(modified.Required) != 10 {
		t.Fatalf("second write: %v", err)
	}
	heap[1].Values[3] = 1 // Unlogged change to the capacity tail.
	wrong, err := s.Step(heap, nil)
	if err != nil {
		t.Fatal(err)
	}
	if ok, err := wrong.Required[14].Claim.Eval(nil); err != nil || ok {
		t.Fatal("dropped frame obligation")
	}
	if _, err := s.Read(structured.Element(left, 2)); !errors.Is(err, structured.ErrUnsupported) {
		t.Fatal("read outside visible length")
	}
}
