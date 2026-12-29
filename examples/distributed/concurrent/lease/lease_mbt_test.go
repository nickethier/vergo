package lease_test

import (
	"context"
	"fmt"
	"math/big"
	"os"
	"slices"
	"testing"
	"time"

	"github.com/nickethier/vergo/examples/distributed/concurrent/lease"
	"github.com/nickethier/vergo/pkg/shared/quint"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

const (
	ttlTicks = 3 // must match TTL in verify/lease.qnt
	tick     = time.Second
	spec     = "verify/lease.qnt"
)

// state mirrors the variables of verify/lease.qnt.
type state struct {
	Now        int64            `json:"now"`
	Holder     string           `json:"holder"`
	Expiry     int64            `json:"expiry"`
	Token      int64            `json:"token"`
	Held       map[string]int64 `json:"held"`
	StoreToken int64            `json:"storeToken"`
	StoreVal   int64            `json:"storeVal"`
	Log        []int64          `json:"log"`
	Rejected   int64            `json:"rejected"`
}

// driver maps model actions onto a Coordinator whose clock is the synctest clock.
type driver struct {
	variant lease.Variant
	start   time.Time
	coord   *lease.Coordinator
	held    map[string]int64 // token each client believes it holds
}

func newDriver(v lease.Variant) func() mbt.Driver[state] {
	return func() mbt.Driver[state] { return &driver{variant: v} }
}

func (d *driver) Reset(context.Context) error {
	d.start = time.Now()
	d.coord = lease.New(ttlTicks*tick, d.variant)
	d.held = map[string]int64{"a": 0, "b": 0}
	return nil
}

func (d *driver) Close() error { return nil }

func (d *driver) Step(_ context.Context, action string, picks itf.Picks) error {
	r := picks.Reader()
	switch action {
	case "acquire":
		client := r.String("acquirer")
		if r.Err() != nil {
			return r.Err()
		}
		if token, err := d.coord.Acquire(client); err == nil {
			d.held[client] = token
		}
	case "renew":
		client := r.String("renewer")
		if r.Err() != nil {
			return r.Err()
		}
		_ = d.coord.Renew(client, d.held[client]) // rejection is a modeled outcome
	case "release":
		client := r.String("releaser")
		if r.Err() != nil {
			return r.Err()
		}
		_ = d.coord.Release(client, d.held[client])
		d.held[client] = 0
	case "write":
		client, value := r.String("writer"), r.Int64("value")
		if r.Err() != nil {
			return r.Err()
		}
		_ = d.coord.Write(d.held[client], value)
	case "tick":
		dt := r.Int("dt")
		if r.Err() != nil {
			return r.Err()
		}
		time.Sleep(time.Duration(dt) * tick)
	default:
		return fmt.Errorf("unknown action %q", action)
	}
	return nil
}

func (d *driver) ticks(t time.Time) int64 { return int64(t.Sub(d.start) / tick) }

func (d *driver) Snapshot(context.Context) (state, error) {
	s := d.coord.Snapshot()
	expiry := int64(0)
	if !s.Expiry.IsZero() {
		expiry = d.ticks(s.Expiry)
	}
	return state{
		Now: d.ticks(time.Now()), Holder: s.Holder, Expiry: expiry, Token: s.Token,
		Held: maps(d.held), StoreToken: s.StoreToken, StoreVal: s.StoreValue,
		Log: s.Accepted, Rejected: s.Rejected,
	}, nil
}

func maps(m map[string]int64) map[string]int64 {
	out := make(map[string]int64, len(m))
	for k, v := range m {
		out[k] = v
	}
	return out
}

func requireQuint(t *testing.T) {
	t.Helper()
	if _, err := quint.Resolve(); err != nil {
		if got := os.Getenv("VERGO_REQUIRE_QUINT"); got == "1" {
			t.Fatalf("Quint required: %v", err)
		}
		t.Skipf("Quint not available: %v", err)
	}
}

func intVar(s itf.State, name string) int64 { return s.Vars[name].(*big.Int).Int64() }

func anyState(tr *itf.Trace, pred func(itf.State) bool) bool {
	return slices.ContainsFunc(tr.States, pred)
}

// Coverage predicates over replayed traces: the model must exercise the
// scenarios the defects hide in, or a green campaign proves little.
var (
	leaseExpired = func(tr *itf.Trace) bool {
		return anyState(tr, func(s itf.State) bool {
			return s.Vars["holder"] != "" && intVar(s, "now") >= intVar(s, "expiry")
		})
	}
	multiTokenWrites = func(tr *itf.Trace) bool {
		return anyState(tr, func(s itf.State) bool {
			log := s.Vars["log"].([]any)
			return len(log) >= 2 && log[0].(*big.Int).Cmp(log[len(log)-1].(*big.Int)) != 0
		})
	}
	staleWriteRejected = func(tr *itf.Trace) bool {
		return anyState(tr, func(s itf.State) bool { return intVar(s, "rejected") > 0 })
	}
)

func config(v lease.Variant) mbt.Config[state] {
	return mbt.Config[state]{
		Spec:           spec,
		Invariant:      "safe",
		Traces:         100,
		MaxSteps:       30,
		Seed:           "1",
		RegressionsDir: "verify/regressions",
		NewDriver:      newDriver(v),
	}
}

// TestLeaseRegressionReplay needs no Quint: the saved trace replays on its own.
func TestLeaseRegressionReplay(t *testing.T) {
	const path = "verify/regressions/stale_write.itf.json"
	cfg := config(lease.Clean)

	got, err := mbt.ReplayFile(t, path, cfg)
	if err != nil || !got.OK() || got.Steps != 7 {
		t.Fatalf("clean replay = %+v, %v; want OK after 7 steps", got, err)
	}

	cfg.NewDriver = newDriver(lease.DefectUnfencedWrite)
	got, err = mbt.ReplayFile(t, path, cfg)
	if err != nil || got.Mismatch == nil {
		t.Fatalf("unfenced replay = %+v, %v; want a mismatch", got, err)
	}
	if got.Mismatch.Step != 7 || got.Mismatch.Action != "write" {
		t.Fatalf("mismatch at step %d action %q; want the stale write at step 7", got.Mismatch.Step, got.Mismatch.Action)
	}
	var diffs []string
	for _, d := range got.Mismatch.Diffs {
		diffs = append(diffs, d.Path)
	}
	if !slices.Equal(diffs, []string{"log[2]", "rejected", "storeToken", "storeVal"}) {
		t.Fatalf("diff paths = %v\n%s", diffs, itf.FormatDiffs(got.Mismatch.Diffs))
	}
	t.Logf("unfenced write caught:\n%s", itf.FormatDiffs(got.Mismatch.Diffs))
}

func TestLeaseMBT(t *testing.T) {
	cfg := config(lease.Clean)
	cfg.Require = map[string]mbt.CoverageGate{
		"lease expired":        {MinTraces: 20, Pred: leaseExpired},
		"multi-token writes":   {MinTraces: 10, Pred: multiTokenWrites},
		"stale write rejected": {MinTraces: 3, Pred: staleWriteRejected},
	}
	report := mbt.Run(t, cfg)
	t.Logf("%d traces (%s): %+v", report.TracesRun, report.TotalDuration, report.Coverage)
}

func TestLeaseNegativeControls(t *testing.T) {
	requireQuint(t)
	for name, v := range map[string]lease.Variant{
		"unfenced write": lease.DefectUnfencedWrite,
		"zombie renew":   lease.DefectZombieRenew,
		"blind release":  lease.DefectBlindRelease,
	} {
		t.Run(name, func(t *testing.T) {
			// Generated traces alone must catch the defect, not the saved regression.
			cfg := config(v)
			cfg.RegressionsDir = ""
			report, err := mbt.Execute(t, cfg)
			if err != nil || report.Status != "mismatch" {
				t.Fatalf("status = %q, %v; want mismatch\n%v", report.Status, err, report.FirstMismatch)
			}
			t.Logf("caught after %d traces: %s", report.TracesRun, report.FirstMismatch)
		})
	}

	t.Run("impossible coverage gate", func(t *testing.T) {
		cfg := config(lease.Clean)
		cfg.Require = map[string]mbt.CoverageGate{
			"impossible": {MinTraces: 1, Pred: func(*itf.Trace) bool { return false }},
		}
		report, err := mbt.Execute(t, cfg)
		if err != nil || report.Status != "coverage_insufficient" {
			t.Fatalf("status = %q, %v; want coverage_insufficient", report.Status, err)
		}
	})
}
