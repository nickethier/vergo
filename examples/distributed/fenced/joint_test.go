package fenced

import (
	"context"
	"errors"
	"slices"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
	"github.com/nickethier/vergo/pkg/simnet"
)

// Preserve A's original grant but lose the sync extending its deadline.
type loseRenewalSync struct{ *simnet.Store[Lease] }

func (s loseRenewalSync) Sync() {
	l := s.Read()
	if l.Epoch != 1 || l.Renewed != 1 {
		s.Store.Sync()
	}
}

type jointState struct {
	Cursor, NextID     int
	Now, A, B          uint64
	Down, ResourceDown bool
	Packets            itf.Set
	Issuer             Lease
	Resource           Resource
	Granted, Decisions []bool
}

type jointDriver struct {
	driver
	cursor int
}

func (d *jointDriver) Step(ctx context.Context, action string, picks itf.Picks) error {
	d.cursor++
	if action != "crashResource" && action != "restartResource" {
		return d.driver.Step(ctx, action, picks)
	}
	if _, err := itf.DecodePicks[struct{}](picks); err != nil {
		return err
	}
	if action == "restartResource" {
		if d.resource.conn != nil {
			return errors.New("resource still running")
		}
		return d.startResource()
	}
	if d.resource.conn == nil {
		return errors.New("resource already stopped")
	}
	if err := d.resource.stop(); err != nil {
		return err
	}
	d.data.Crash()
	return nil
}

func (d *jointDriver) Snapshot(ctx context.Context) (jointState, error) {
	s, err := d.driver.Snapshot(ctx)
	if err != nil {
		return jointState{}, err
	}
	return jointState{
		Cursor: d.cursor, NextID: s.NextID, Now: s.Now, A: s.A, B: s.B,
		Down: s.Down, ResourceDown: d.resource.conn == nil, Packets: s.Packets,
		Issuer: d.lease.Durable(), Resource: d.data.Durable(),
		Granted: slices.Clone(d.granted), Decisions: slices.Clone(d.decisions),
	}, nil
}

func jointCampaign() mbt.Config[jointState] {
	lifecycle := mbt.Sequence("renew", "duplicate", "crash", "restart", "write", "crashResource", "restartResource", "deliver")
	final := mbt.Transition(func(before, after itf.State) bool {
		granted, err := itf.Decode[[]bool](after.Vars["granted"])
		decisions, derr := itf.Decode[[]bool](after.Vars["decisions"])
		pick := after.Picks.Reader()
		return err == nil && derr == nil && after.Action == "deliver" && pick.Int("id") == 5 && pick.Err() == nil &&
			count(after, "cursor") == 24 &&
			before.Vars["resourceDown"] == false && after.Vars["down"] == false &&
			slices.Equal(granted, []bool{true, false, true}) && slices.Equal(decisions, []bool{true, true, false})
	})
	both := mbt.Predicate(func(tr *itf.Trace) bool { return lifecycle(tr) && final(tr) }).AtLeast(1)
	return mbt.Config[jointState]{
		Spec: "verify/joint.qnt", Module: "joint", Invariant: "safe",
		Traces: 1, MaxSteps: 24, Seed: "42", RegressionsDir: "verify/joint",
		NewDriver: func() mbt.Driver[jointState] { return &jointDriver{} },
		Require: map[string]mbt.CoverageGate{
			"both recoveries":       both.In(mbt.Generated),
			"saved both recoveries": both.In(mbt.Saved),
		},
	}
}

func TestJointRecoveryMBT(t *testing.T) { mbt.Run(t, jointCampaign()) }

func TestJointRegression(t *testing.T) {
	// First compare every field, including both synced records. Then
	// replay each fault observing only the wire, clients and decisions
	// to expose the first protocol consequence after restart.
	for _, tc := range []struct {
		name, fault     string
		projected       bool
		step            int
		path, want, got string
	}{
		{"clean", "", false, 24, "", "", ""},
		{"issuer-durable", "lost-renewal", false, 5, "issuer.until", "4", "2"},
		{"issuer-decision", "lost-renewal", true, 14, "granted[1]", "false", "true"},
		{"resource-durable", "lost-fence", false, 21, "resource.high", "2", "1"},
		{"resource-decision", "lost-fence", true, 24, "decisions[2]", "false", "true"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			cfg := jointCampaign()
			d := &jointDriver{driver: driver{fault: tc.fault}}
			cfg.NewDriver = func() mbt.Driver[jointState] { return d }
			if tc.projected {
				cfg.Observe = []string{"cursor", "now", "a", "b", "down", "resourceDown", "packets", "nextID", "granted", "decisions"}
			}
			r, err := mbt.ReplayFile(t, "verify/joint/restarts.itf.json", cfg)
			if err != nil || r.DriverErr != nil || r.Steps != tc.step {
				t.Fatalf("unexpected replay: %+v %v", r, err)
			}
			if d.issuer.conn != nil || d.resource.conn != nil || d.clients[0].conn != nil || d.clients[1].conn != nil || len(d.wire.Pending()) != 0 {
				t.Fatal("joint replay left a node or datagram active")
			}
			if tc.fault == "" {
				if !r.OK() || d.lease.Durable() != (Lease{Owner: "b", Epoch: 2, Until: 6, Renewed: 1}) || d.data.Durable() != (Resource{High: 2, Writes: 2, Rejected: 1}) {
					t.Fatalf("clean replay: %+v %v %v", r, d.lease.Durable(), d.data.Durable())
				}
				return
			}
			if r.Mismatch == nil || r.Mismatch.Action != "deliver" || !slices.ContainsFunc(r.Mismatch.Diffs, func(diff itf.FieldDiff) bool {
				return diff.Path == tc.path && diff.Want == tc.want && diff.Got == tc.got
			}) {
				t.Fatalf("expected %s divergence at step %d, got %v", tc.path, tc.step, r.Mismatch)
			}
		})
	}
}
