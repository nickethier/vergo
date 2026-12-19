package dnspilot

import (
	"slices"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

// The chosen reply overtakes an older reply for the other question.
func reordered(before, after itf.State) bool {
	if after.Action != "deliver" {
		return false
	}
	pick := after.Picks.Reader()
	id := pick.Int("id")
	if pick.Err() != nil {
		return false
	}
	type packet struct {
		ID        int `quint:"id"`
		Tx, Rcode int
	}
	var replies []packet
	for _, raw := range before.Vars["packets"].(itf.Set).Elements {
		p, err := itf.Decode[packet](raw)
		if err != nil {
			panic(err)
		}
		if p.Rcode != 0 {
			replies = append(replies, p)
		}
	}
	for _, p := range replies {
		if p.ID == id {
			for _, q := range replies {
				if q.ID < id && q.Tx != p.Tx {
					return true
				}
			}
		}
	}
	return false
}

func campaign() mbt.Config[snapshot] {
	both := mbt.Reaches(func(s itf.State) bool {
		a, err := itf.Decode[int](s.Vars["failed"])
		if err != nil {
			panic(err)
		}
		b, err := itf.Decode[int](s.Vars["refused"])
		if err != nil {
			panic(err)
		}
		return a > 0 && b > 0
	})
	return mbt.Config[snapshot]{
		Spec: "verify/dns.qnt", Module: "dns", Invariant: "safe", Traces: 50, MaxSteps: 24, Seed: "42",
		RegressionsDir: "verify/regressions",
		NewDriver:      func() mbt.Driver[snapshot] { return &driver{} },
		Require: map[string]mbt.CoverageGate{
			"both routes":      both.AtLeast(5).In(mbt.Generated),
			"drop":             mbt.Action("drop").AtLeast(5).In(mbt.Generated),
			"duplicate":        mbt.Action("duplicate").AtLeast(5).In(mbt.Generated),
			"reply overtakes":  mbt.Transition(reordered).AtLeast(1).In(mbt.Generated),
			"saved overtaking": mbt.Transition(reordered).AtLeast(1).In(mbt.Saved),
		},
	}
}

func TestDNSMBT(t *testing.T) { mbt.Run(t, campaign()) }

func TestDNSReplay(t *testing.T) {
	tr, err := itf.ReadFile("verify/regressions/reorder.itf.json")
	if err != nil {
		t.Fatal(err)
	}
	for _, mutant := range []bool{false, true} {
		cfg := campaign()
		d := &driver{omitRoute: mutant}
		cfg.NewDriver = func() mbt.Driver[snapshot] { return d }
		r := mbt.ReplayTrace(t, "reorder", "", 0, tr, cfg)
		if r.DriverErr != nil || !d.closed || len(d.wire.Pending()) != 0 {
			t.Fatalf("mutant=%t close=%t driver=%v", mutant, d.closed, r.DriverErr)
		}
		if !mutant {
			if !r.OK() || r.Steps != 12 || d.failed != 2 || d.refused != 1 {
				t.Fatalf("unexpected replay %+v", r)
			}
		} else if r.Mismatch == nil || r.Mismatch.Step != 4 || r.Mismatch.Action != "deliver" ||
			!slices.Equal(r.Mismatch.Diffs, []itf.FieldDiff{
				{Path: "packets", Kind: "missing", Want: `{"id": 4, "rcode": 2, "tx": 1}`},
				{Path: "packets", Kind: "unexpected", Got: `{"id": 4, "rcode": 5, "tx": 1}`},
			}) {
			t.Fatalf("missing route divergence: %+v", r)
		}
		t.Logf("mutant=%t steps=%d duration=%v mismatch=%v", mutant, r.Steps, r.Duration, r.Mismatch)
	}
}
