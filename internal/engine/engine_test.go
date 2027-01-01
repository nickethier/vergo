package engine

import (
	"context"
	"github.com/nickethier/vergo/internal/logic"
	"testing"
	"time"
)

type runFunc func(context.Context, Request) Attempt

func (f runFunc) Run(ctx context.Context, r Request) Attempt { return f(ctx, r) }
func sample(t *testing.T) Request {
	t.Helper()
	o, err := logic.New(logic.Spec{Width: 64, Inputs: []logic.Sort{logic.Bool}, Nodes: []logic.Node{{Op: logic.Arg, Sort: logic.Bool}}})
	if err != nil {
		t.Fatal(err)
	}
	return Request{"one", o, time.Second, Native | Lean, RequireBoth}
}
func TestBinding(t *testing.T) {
	r := sample(t)
	a := r.Reply(Native, Candidate, "")
	a.Artifact = &Artifact{"v1", []byte{1}}
	w := r.Reply(Native, Witness, "")
	w.Witness = &Assignment{[]uint64{0}}
	for _, v := range []Attempt{a, w, r.Reply(Native, Unknown, "no match")} {
		if err := v.Validate(r, Native); err != nil {
			t.Fatal(err)
		}
	}
	rejected := r.Reply(Native, Error, "audit failed")
	rejected.InvalidEvidence = true
	if err := rejected.Validate(r, Native); err != nil {
		t.Fatal(err)
	}
	for _, x := range []Attempt{a, w, r.Reply(Native, Unknown, "no match")} {
		x.InvalidEvidence = true
		if x.Validate(r, Native) == nil {
			t.Fatal("accepted invalid evidence flag", x)
		}
	}
	bad := []Attempt{r.Reply(Native, Unknown, ""), r.Reply(Native, "bogus", "x"), r.Reply(Native, Candidate, ""), r.Reply(Lean, Unknown, "x")}
	for _, change := range []func(*Attempt){
		func(x *Attempt) { x.Witness = w.Witness }, func(x *Attempt) { x.ObligationID = logic.ID{} }, func(x *Attempt) { x.RequestID = "older" }, func(x *Attempt) { x.Reason = "failed" },
	} {
		x := a
		change(&x)
		bad = append(bad, x)
	}
	w.Witness.Inputs[0] = 1
	for _, x := range append(bad, w) {
		if x.Validate(r, Native) == nil {
			t.Fatalf("accepted %+v", x)
		}
	}
}
func TestDispatch(t *testing.T) {
	r := sample(t)
	ctx, cancel := context.WithCancel(t.Context())
	calls := 0
	f := runFunc(func(ctx context.Context, q Request) Attempt {
		calls++
		if _, ok := ctx.Deadline(); !ok {
			t.Fatal("missing deadline")
		}
		a := q.Reply(Native, Unknown, "no match")
		*q.Goal = logic.Obligation{}
		return a
	})
	a, err := Execute(ctx, r, Native, f)
	if err != nil || a.Status != Unknown || r.Validate(Native) != nil {
		t.Fatal(a, err)
	}
	cancel()
	a, err = Execute(ctx, r, Native, f)
	if err != nil || a.Status != Cancelled || calls != 1 {
		t.Fatal(a, err)
	}
	for _, mutate := range []func(*Request){
		func(q *Request) { q.ID = "" }, func(q *Request) { q.Goal = nil }, func(q *Request) { q.Budget = 0 }, func(q *Request) { q.Allowed = Lean }, func(q *Request) { q.Policy = "none" },
	} {
		q := r
		mutate(&q)
		if _, err := Execute(t.Context(), q, Native, f); err == nil || calls != 1 {
			t.Fatal(q)
		}
	}
	r.Budget = time.Millisecond
	a, err = Execute(t.Context(), r, Lean, runFunc(func(ctx context.Context, q Request) Attempt { <-ctx.Done(); return q.Reply(Lean, Unknown, "late") }))
	if err != nil || a.Status != Timeout {
		t.Fatal(a, err)
	}
	if _, err := Execute(t.Context(), r, Native, runFunc(func(context.Context, Request) Attempt { return Attempt{} })); err == nil {
		t.Fatal("accepted malformed reply")
	}
}
