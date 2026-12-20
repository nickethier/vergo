package turnpilot

import (
	"slices"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

func retryDelivered(before, after itf.State) bool {
	if after.Action != "deliver" {
		return false
	}
	id, err := itf.DecodePicks[struct {
		ID int `quint:"id"`
	}](after.Picks)
	if err != nil {
		return false
	}
	var clients []int
	for _, v := range before.Vars["allocated"].(itf.Set).Elements {
		client, err := itf.Decode[int](v)
		if err != nil {
			panic(err)
		}
		clients = append(clients, client)
	}
	for _, v := range before.Vars["packets"].(itf.Set).Elements {
		p, err := itf.Decode[struct {
			ID     int `quint:"id"`
			Client int
			Reply  bool
		}](v)
		if err != nil {
			panic(err)
		}
		if p.ID == id.ID {
			return !p.Reply && slices.Contains(clients, p.Client)
		}
	}
	return false
}

func campaign() mbt.Config[snapshot] {
	seen := func(field string) mbt.Predicate {
		return mbt.Reaches(func(s itf.State) bool { return s.Vars[field] == true })
	}
	return mbt.Config[snapshot]{
		Spec: "verify/pilot.qnt", Module: "pilot", Invariant: "safe", Traces: 50, MaxSteps: 16, Seed: "42", RegressionsDir: "verify/regressions",
		NewDriver: func() mbt.Driver[snapshot] { return &driver{} },
		Require: map[string]mbt.CoverageGate{
			"reply wins":        seen("replyWon").AtLeast(5).In(mbt.Generated),
			"timeout wins":      seen("timeoutWon").AtLeast(5).In(mbt.Generated),
			"cached allocation": mbt.Transition(retryDelivered).AtLeast(5).In(mbt.Generated),
			"saved reply":       seen("replyWon").AtLeast(1).In(mbt.Saved),
			"saved timeout":     seen("timeoutWon").AtLeast(1).In(mbt.Saved),
			"saved retry":       mbt.Transition(retryDelivered).AtLeast(1).In(mbt.Saved),
		},
	}
}
func TestTURNMBT(t *testing.T) { mbt.Run(t, campaign()) }

func TestTURNReplay(t *testing.T) {
	for _, tc := range []struct {
		name    string
		noRetry bool
	}{{"reply", false}, {"timeout", false}, {"timeout", true}} {
		d := &driver{noRetry: tc.noRetry}
		cfg := campaign()
		cfg.NewDriver = func() mbt.Driver[snapshot] { return d }
		r, err := mbt.ReplayFile(t, "verify/regressions/"+tc.name+".itf.json", cfg)
		if err != nil || r.DriverErr != nil || !d.closed || d.peakTimers != 2 || d.peakReads < 4 {
			t.Fatalf("%+v: %v %+v", tc, err, r)
		}
		t.Logf("case=%s noRetry=%t duration=%s reads=%d timers=%d", tc.name, tc.noRetry, r.Duration, d.peakReads, d.peakTimers)
		if tc.noRetry {
			if r.Mismatch == nil || r.Mismatch.Step != 5 || r.Mismatch.Action != "timeout" || !slices.ContainsFunc(r.Mismatch.Diffs, func(f itf.FieldDiff) bool { return f.Path == "attempts[0]" && f.Want == "2" && f.Got == "1" }) {
				t.Fatalf("missing retry was not detected: %v", r.Mismatch)
			}
		} else if !r.OK() || r.Steps != 16 || len(d.ports) != 2 || !d.clients[0].success || d.clients[1].success != (tc.name == "reply") {
			t.Fatalf("%+v: unexpected replay: %+v", tc, r)
		}
	}
}
