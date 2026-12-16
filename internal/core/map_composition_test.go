package core_test

import (
	"encoding/json"
	"os/exec"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func TestMapBranchComposition(t *testing.T) {
	enterProbeModule(t, `package probe
func add[T ~uint16 | ~uint64](x T) T { return x+1 }
func Change[T ~uint16 | ~uint64](m, other map[bool]T, key bool, limit T) (T,bool) {
	if m == nil { return 0,false }
	v,ok := m[key]
	next:=limit
	if ok && v >= limit {
		next=add(v)
	}
	m[key]=next
	return other[key],ok
}
func empty(x uint64) bool {return x==0}
func HasCount(m map[bool]uint64,key bool) bool {return !empty(m[key])}
func Guard(m map[bool]uint64, key bool) uint64 {
	v:=add(m[key])
	if key { return add(v) }
	return v
}
func Late(m,n map[bool]uint64,b bool){ if b {m[b]=1}; n[b]=2 }
func Escape(m,n map[bool]uint64,b bool)uint64{if b{m=n};return m[b]}
func Loop(m map[bool]uint64,b bool){for b {m[b]++}}
func Divide(x uint64)uint64{return 7/x}
func Partial(m map[bool]uint64,b bool){m[b]=2; if b {_=Divide(m[b])}}
`)
	if _, err := core.Load(".", ".", "Escape"); err == nil {
		t.Fatal("accepted a map-valued join")
	}
	loop := evalLoad(t, ".", ".", "Loop")
	zero := fields(0, 0, 0, 0)
	out, err := core.ExecuteFuel(loop, []core.Value{{Word: 1}, {}, zero, zero, {Word: 1}}, 4)
	if err != nil || out.Status != core.Exhausted || out.PostState != nil {
		t.Fatalf("nonterminating loop: %+v %v", out, err)
	}
	p := evalLoad(t, ".", ".", "Change[uint16]")
	if len(p.Callees) != 1 {
		t.Fatalf("expected shared helper, got %d", len(p.Callees))
	}
	raw, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	var restored core.Program
	if err := json.Unmarshal(raw, &restored); err != nil {
		t.Fatal(err)
	}
	observer := fields(1, 11, 1, 12)
	for _, tc := range []struct{ id, peer, present, before, next, seen uint64 }{
		{0, 2, 1, 5, 5, 0},     // early return, nil placeholder untouched
		{1, 1, 1, 65535, 0, 0}, // wrap and read through an alias
		{1, 1, 0, 50, 4, 4},    // missing, ignore stale payload
		{1, 2, 1, 3, 4, 12},    // present and below threshold, distinct observer
		{1, 0, 1, 4, 5, 0},     // nil observer
	} {
		input := fields(1, 9, tc.present, tc.before)
		args := []core.Value{{Word: tc.id}, {Word: tc.peer}, input, observer, {Word: 1}, {Word: 4}}
		updated := fields(1, 9, 1, tc.next)
		peer := observer
		if tc.id == tc.peer {
			peer = updated
		}
		ok := tc.present
		if tc.id == 0 {
			ok = 0
		}
		want := []core.Value{{Word: tc.seen}, {Word: ok}, updated, peer}
		got, err := core.Eval(&restored, args)
		if err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("%+v: got %v, %v; want %v", tc, got, err, want)
		}
	}
	nonzero := evalLoad(t, ".", ".", "HasCount")
	for _, id := range []uint64{0, 1} {
		got, err := core.Eval(nonzero, []core.Value{{Word: id}, {}, observer, observer, {Word: 1}})
		if err != nil || got[0].Word != id {
			t.Fatalf("negated helper: %v %v", got, err)
		}
	}
	guard := evalLoad(t, ".", ".", "Guard")
	for _, q := range []*core.Program{guard, nonzero, &restored, evalLoad(t, ".", ".", "Late"), evalLoad(t, ".", ".", "Partial")} {
		model, err := core.Render(q, "auto")
		if err != nil {
			t.Fatal(err)
		}
		if _, err := exec.LookPath("lean"); err == nil {
			if _, out, err := check.Run(model + pageOracleAudit); err != nil {
				t.Fatalf("%s: %v %.1000s", q.Function, err, out)
			}
		}
	}
	for _, k := range []uint64{0, 1} {
		got, err := core.Eval(guard, []core.Value{{Word: 1}, {}, observer, observer, {Word: k}})
		if err != nil || got[0].Word != 12+2*k {
			t.Fatalf("guard %d: %v %v", k, got, err)
		}
	}
}
