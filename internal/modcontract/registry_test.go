package modcontract

import (
	"testing"

	"github.com/nickethier/vergo/internal/logic"
)

func TestCollect(t *testing.T) {
	a, b := Target{Package: "quota", Name: "Remaining"}, Target{Package: "quota", Name: "Left"}
	p, err := logic.New(logic.Spec{Width: 64, Nodes: []logic.Node{{Op: logic.Const, Sort: logic.Bool, Value: 1}}})
	if err != nil {
		t.Fatal(err)
	}
	d := Declaration{Target: a, Clauses: []Clause{{Kind: Requires, Label: "valid", Predicate: p}}}
	e := d
	e.Target = b
	for _, bad := range []map[Target][]Target{{a: {a}}, {a: {b}, b: {a}}, {a: {{}}}, {{}: {a}}} {
		if r, err := Collect([]Declaration{d, e}, bad); err == nil || r != nil {
			t.Errorf("accepted invalid dependencies %v", bad)
		}
	}
	for _, bad := range [][]Declaration{{d, d}, {{Target: a}}, {{Target: a, Clauses: []Clause{d.Clauses[0], d.Clauses[0]}}}} {
		if r, err := Collect(bad, nil); err == nil || r != nil {
			t.Errorf("accepted invalid declarations %v", bad)
		}
	}
	r, err := Collect([]Declaration{d, e}, map[Target][]Target{b: {a}})
	if err != nil {
		t.Fatal(err)
	}
	d.Clauses[0].Label = "modified"
	*p = logic.Obligation{}
	if c := r[a].Clauses[0]; c.Label != "valid" || len(c.Predicate.Bytes()) == 0 {
		t.Fatal("registry aliases source data")
	}
}
