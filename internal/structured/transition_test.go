package structured

import (
	"crypto/sha256"
	"errors"
	"math"
	"os/exec"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/leanengine"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/native"
)

func overlap() (Transition, logic.Spec) {
	s := logic.Spec{Width: 64}
	for i := range 4 {
		s.Inputs = append(s.Inputs, logic.BV64)
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Arg, Sort: logic.BV64, Value: uint64(i)})
	}
	a := Object{Values: []uint32{0, 1, 2, 3}}
	// copy(a[1:3], a[:2]) must use the pre-copy values. The second
	// allocation is an array value copy and must remain unchanged.
	dst := View{Object: 1, Offset: 1, Len: 2, Cap: 3}
	all := View{Object: 1, Len: 4, Cap: 4}
	return Transition{
		Before: Heap{a, a},
		After:  Heap{{Values: []uint32{0, 0, 1, 3}}, a},
		Frame:  []Place{Element(all, 1), Element(all, 2)},
		Writes: []Write{{Element(dst, 0), 0}, {Element(dst, 1), 1}},
	}, s
}

func TestOverlap(t *testing.T) {
	tr, s := overlap()
	site := logic.Origin{Program: "array", Site: "copy"}
	checks, err := tr.Obligations(site, s)
	if err != nil || len(checks) != 8 {
		t.Fatalf("%v %v", err, checks)
	}
	var adapter *leanengine.Adapter
	if _, err := exec.LookPath(lean.Command()); err == nil {
		adapter, err = leanengine.New(t.Context(), leanengine.Persistent)
		if err != nil {
			t.Fatal(err)
		}
		defer adapter.Close()
	}
	start := time.Now()
	for _, c := range checks {
		r := engine.Request{ID: c.Origin.Site, Goal: c.Claim, Allowed: engine.Native | engine.Lean, Policy: engine.RequireReplay, Budget: time.Minute}
		a, e := engine.Execute(t.Context(), r, engine.Native, native.Runner{})
		if e != nil || a.Status != engine.Candidate {
			t.Fatal(e, a)
		}
		wire := a.Artifact.Bytes
		if _, e = certificate.Check(t.Context(), c.Claim, wire); e != nil {
			t.Fatal(e)
		}
		if adapter != nil {
			if _, e = adapter.Replay(t.Context(), r, wire, sha256.Sum256(wire)); e != nil {
				t.Fatal(e)
			}
		}
	}
	t.Logf("eight checks including Lean when available: %v", time.Since(start))
	for _, a := range [][4]uint64{{1, 2, 3, 4}, {math.MaxUint64, 0, 1, 2}, {0, 0, 0, 0}} {
		old := a
		copy(a[1:3], a[:2])
		for i, v := range tr.After[0].Values {
			if old[v] != a[i] {
				t.Fatal(a, i)
			}
		}
	}
	// Forge an in-place forward copy. Its second write must fail even
	// though the other seven frame equalities still check.
	tr.After[0].Values[2] = 0
	bad, err := tr.Obligations(site, s)
	if err != nil {
		t.Fatal(err)
	}
	if ok, e := bad[2].Claim.Eval([]uint64{1, 2, 3, 4}); e != nil || ok {
		t.Fatal(ok, e)
	}
}

func TestRejectStorage(t *testing.T) {
	for _, mutate := range []func(*Transition){
		func(tr *Transition) { tr.Frame = tr.Frame[1:] },
		func(tr *Transition) { tr.Writes[1].Target = tr.Frame[0] },
		func(tr *Transition) { tr.Writes[1].Value = 99 },
		func(tr *Transition) { tr.Writes[0].Target.view.Object = 0 },
		func(tr *Transition) { tr.Writes[0].Target.view.Object = 2 },
		func(tr *Transition) { tr.Writes[0].Target.index = 2 },
		func(tr *Transition) { tr.Writes[0].Target.index = -1 },
		func(tr *Transition) { tr.Writes[0].Target.view.Offset = math.MaxInt },
		func(tr *Transition) { tr.After = tr.After[:1] },
		func(tr *Transition) { tr.After[0].Values = tr.After[0].Values[:1] },
		func(tr *Transition) { tr.After[0].Fields = []string{"a", "b", "c", "d"} },
		func(tr *Transition) { tr.Frame[0] = Field(1, "x") },
	} {
		tr, s := overlap()
		mutate(&tr)
		checks, err := tr.Obligations(logic.Origin{Program: "array", Site: "copy"}, s)
		if !errors.Is(err, ErrUnsupported) || checks != nil {
			t.Fatalf("%v %+v", err, tr)
		}
	}
}

func TestHeader(t *testing.T) {
	for _, v := range []View{{}, {Object: 1}} {
		if v.Validate(0) != nil {
			t.Fatal(v)
		}
		if _, err := v.Index(0, 0); err == nil {
			t.Fatal(v)
		}
	}
	if (View{}).Validate(1) == nil {
		t.Fatal("nil backing has content")
	}
	for _, v := range []View{{1, -1, 0, 1}, {1, 0, -1, 2}, {1, 0, 2, 1}, {1, 2, 1, 2}, {1, 1, 1, math.MaxInt}} {
		if v.Validate(3) == nil {
			t.Fatal(v)
		}
	}
	if _, err := RangeChecks(8); err == nil {
		t.Fatal("bad target")
	}
	for _, width := range []uint8{32, 64} {
		claims, err := RangeChecks(width)
		if err != nil || len(claims) != 3 {
			t.Fatal(err)
		}
		maxWord := uint64(1)<<width - 1
		for _, x := range claims {
			for _, inputs := range [][]uint64{{1, 1, 2, 3, 4, 1}, {1, maxWord - 1, 1, 1, maxWord, 0}, {1, 0, maxWord, maxWord, maxWord, maxWord - 1}} {
				if ok, e := x.Claim.Eval(inputs); e != nil || !ok {
					t.Fatal(e, inputs)
				}
			}
		}
	}
}
