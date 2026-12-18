package conform

import (
	"github.com/nickethier/vergo/internal/core"
	"testing"
)

func TestCompare(t *testing.T) {
	p := Plan{Results: []Field{{"result[0]", "bool", 1, false}}, PostState: []Field{{"postState[0].N", "uint64", 64, false}}}
	cs := []Case{{Version, "a", nil}, {Version, "b", nil}}
	a := Observation{Version, "a", core.Returned, []string{"false"}, []string{"0"}, ""}
	b := Observation{Version, "b", core.Returned, []string{"true"}, []string{"42"}, ""}
	lean := []Observation{a, b}
	got, err := p.Compare(cs, lean, []Observation{b, a})
	if err != nil || got.Compared != 2 || got.First != nil {
		t.Fatal(got, err)
	}
	for _, bad := range [][]Observation{{a}, {a, a}, {a, {Version: Version, ID: "z"}}, {a, {Version: Version, ID: "b", Status: core.Returned}}} {
		if _, err := p.Compare(cs, lean, bad); err == nil {
			t.Fatal("accepted", bad)
		}
	}
	if _, err := p.Compare(nil, nil, nil); err == nil {
		t.Fatal("accepted empty run")
	}
	a.PostState = []string{"1"}
	b.Results = []string{"false"}
	got, err = p.Compare(cs, lean, []Observation{b, a})
	if err != nil || got.Mismatched != 2 || got.Path != "postState[0].N" || got.First.Case.ID != "a" {
		t.Fatal(got, err)
	}
}

func TestCompareFailures(t *testing.T) {
	p := Plan{}
	x := Observation{Version: Version, ID: "x", Status: core.Panicked}
	for _, tc := range []struct {
		status                                        core.ExecutionStatus
		compared, mismatch, rejected, exhausted, bare int
	}{
		{core.Returned, 1, 1, 0, 0, 0}, {core.Panicked, 1, 0, 0, 0, 1},
		{core.Rejected, 0, 0, 1, 0, 0}, {core.Exhausted, 0, 0, 0, 1, 0},
	} {
		l := x
		l.Status = tc.status
		got, err := p.Compare([]Case{{Version, "x", nil}}, []Observation{l}, []Observation{x})
		if err != nil || got.Compared != tc.compared || got.Mismatched != tc.mismatch || got.Exhausted != tc.exhausted || got.Rejected != tc.rejected || got.PanicStatusOnly != tc.bare {
			t.Fatal(got, err)
		}
	}
}
