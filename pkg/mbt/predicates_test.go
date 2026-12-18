package mbt_test

import (
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

func TestCoveragePredicates(t *testing.T) {
	tr, err := itf.Parse([]byte(`{"states":[
		{"mbt::actionTaken":"init","up":true},
		{"mbt::actionTaken":"crash","mbt::nondetPicks":{"node":"a"},"up":false},
		{"mbt::actionTaken":"crash","mbt::nondetPicks":{"node":"b"}},
		{"mbt::actionTaken":"crash","mbt::nondetPicks":{"node":"c"}},
		{"mbt::actionTaken":"restart","mbt::nondetPicks":{"node":"b"}},
		{"mbt::actionTaken":"heal","mbt::nondetPicks":{"node":"a"}}
	]}`))
	if err != nil {
		t.Fatal(err)
	}
	for name, p := range map[string]mbt.Predicate{
		"action":                  mbt.Action("restart"),
		"sequence":                mbt.Sequence("crash", "heal"),
		"overlapping consecutive": mbt.Consecutive("crash", "crash", "restart"),
		"same node":               mbt.SamePick("node", "crash", "restart"),
		"initial":                 mbt.Observation("up"),
		"transition": mbt.Transition(func(before, after itf.State) bool {
			return before.Vars["up"] == true && after.Vars["up"] == false
		}),
	} {
		g := p.AtLeast(2).In(mbt.Generated)
		if !g.Pred(tr) || g.MinTraces != 2 || g.Scope != mbt.Generated {
			t.Error(name)
		}
	}
	for name, p := range map[string]mbt.Predicate{
		"initial action":  mbt.Action("init"),
		"nonadjacent":     mbt.Consecutive("crash", "heal"),
		"out of order":    mbt.Sequence("restart", "crash"),
		"missing flag":    mbt.Observation("other"),
		"missing pick":    mbt.SamePick("other", "crash", "restart"),
		"different nodes": mbt.SamePick("node", "crash", "restart", "heal"),
		"missing repeat":  mbt.Sequence("heal", "heal"),
	} {
		if p(tr) {
			t.Error(name)
		}
	}
}
