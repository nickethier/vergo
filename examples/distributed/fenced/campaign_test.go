package fenced

import (
	"slices"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

func count(s itf.State, name string) int {
	n, err := itf.Decode[int](s.Vars[name])
	if err != nil {
		panic(err)
	}
	return n
}

func positive(name string) mbt.Predicate {
	return mbt.Reaches(func(s itf.State) bool {
		return count(s, name) > 0
	})
}

func campaign() mbt.Config[state] {
	equal := mbt.Transition(equalAccepted).AtLeast(1)
	stale := mbt.Transition(staleRejected).AtLeast(1)
	return mbt.Config[state]{
		Spec: "verify/fenced.qnt", Module: "fenced", Invariant: "safe", Traces: 100, MaxSteps: 64, Seed: "42", RegressionsDir: "verify/regressions",
		NewDriver: func() mbt.Driver[state] { return &driver{} },
		Require: map[string]mbt.CoverageGate{
			"both clients learn grants": mbt.Reaches(func(s itf.State) bool {
				return count(s, "a") > 0 && count(s, "b") > 0
			}).AtLeast(5).In(mbt.Generated),
			"renewal":              positive("renewed").AtLeast(3).In(mbt.Generated),
			"duplicate renewal":    mbt.Reaches(func(s itf.State) bool { return s.Vars["duplicateRenewalSeen"] == true }).AtLeast(1).In(mbt.Generated),
			"recovered grant":      mbt.Reaches(func(s itf.State) bool { return s.Vars["recoveredGrantSeen"] == true }).AtLeast(5).In(mbt.Generated),
			"expired before fence": positive("expiredWrites").AtLeast(5).In(mbt.Generated),
			"old write rejected":   stale.In(mbt.Generated),
			"equal write accepted": equal.In(mbt.Generated),
			"partition then heal":  mbt.Sequence("partition", "heal").AtLeast(3).In(mbt.Generated),
			"lost packet":          mbt.Action("drop").AtLeast(3).In(mbt.Generated),
			"duplicated packet":    mbt.Action("duplicate").AtLeast(3).In(mbt.Generated),
			"wall jump":            mbt.Action("jump").AtLeast(3).In(mbt.Generated),
			"saved stale write":    stale.In(mbt.Saved),
			"saved equal write":    equal.In(mbt.Saved),
		},
	}
}

func TestFencedMBT(t *testing.T) { mbt.Run(t, campaign()) }

// Each fault must change the intended decision before the end of its
// saved execution. Decode errors and teardown failures cannot count.
func TestFencedRegression(t *testing.T) {
	for _, tc := range []struct {
		name, action, field, want, got string
		step                           int
	}{
		{"clock", "deliver", "epoch", "1", "2", 7}, {"unsynced", "crash", "epoch", "1", "0", 6},
		{"renewal", "deliver", "until", "5", "7", 14}, {"stale", "deliver", "rejected", "1", "0", 45},
		{"equal", "deliver", "rejected", "0", "1", 7},
	} {
		t.Run(tc.name, func(t *testing.T) {
			cfg := campaign()
			for _, fault := range []string{"", tc.name} {
				d := &driver{fault: fault}
				cfg.NewDriver = func() mbt.Driver[state] { return d }
				r, err := mbt.ReplayFile(t, "verify/regressions/"+tc.name+".itf.json", cfg)
				if err != nil || r.DriverErr != nil {
					t.Fatal(err, r.DriverErr)
				}
				if fault == "" {
					if !r.OK() {
						t.Fatal(r.Mismatch)
					}
					continue
				}

				if fault == "equal" && (!d.badDecision || d.staleRejected || d.equalAccepted || d.data.Read().High != 1) {
					t.Fatal("expected false rejection at fence 1 with neither write witness")
				}
				if r.Mismatch == nil || r.Mismatch.Action != tc.action || r.Steps != tc.step || !slices.ContainsFunc(r.Mismatch.Diffs, func(diff itf.FieldDiff) bool {
					return diff.Path == tc.field && diff.Want == tc.want && diff.Got == tc.got
				}) {
					t.Fatalf("expected %s to diverge at %d, got %v", fault, tc.step, r.Mismatch)
				}
			}
		})
	}
}
