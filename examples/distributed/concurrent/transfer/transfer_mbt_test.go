package transfer_test

import (
	"context"
	"fmt"
	"math/big"
	"os"
	"testing"

	"github.com/nickethier/vergo/examples/distributed/concurrent/transfer"
	"github.com/nickethier/vergo/pkg/shared/quint"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

// Initial pool and ids; they must match verify/ledger.qnt.
const (
	initA = 6
	initB = 0
	spec  = "verify/ledger.qnt"
)

var modelIDs = []string{"r1", "r2", "r3", "r4"}

// state mirrors the compared variables of verify/ledger.qnt. The model's
// retries counter is bookkeeping for observations and is left out.
type state struct {
	PoolA  uint64            `json:"poolA"`
	PoolB  uint64            `json:"poolB"`
	Status map[string]string `json:"status"`
	Amount map[string]uint64 `json:"amount"`
}

// driver maps model actions onto a Ledger, serially.
type driver struct {
	defect transfer.Defect
	ledger *transfer.Ledger
}

func newDriver(d transfer.Defect) func() mbt.Driver[state] {
	return func() mbt.Driver[state] { return &driver{defect: d} }
}

func (d *driver) Reset(context.Context) error {
	d.ledger = transfer.NewDefect(initA, initB, d.defect)
	return nil
}

func (d *driver) Close() error { return nil }

func (d *driver) Step(_ context.Context, action string, picks itf.Picks) error {
	r := picks.Reader()
	id := r.String("id")
	switch action {
	case "reserve":
		n := r.Uint64("n")
		if r.Err() != nil {
			return r.Err()
		}
		d.ledger.Reserve(id, n) // rejection is a modeled outcome
	case "commit":
		if r.Err() != nil {
			return r.Err()
		}
		d.ledger.Commit(id)
	case "abort":
		if r.Err() != nil {
			return r.Err()
		}
		d.ledger.Abort(id)
	default:
		return fmt.Errorf("unknown action %q", action)
	}
	return nil
}

func (d *driver) Snapshot(context.Context) (state, error) {
	s := d.ledger.Snapshot()
	out := state{PoolA: s.Pool.A, PoolB: s.Pool.B, Status: map[string]string{}, Amount: map[string]uint64{}}
	for _, id := range modelIDs {
		r, ok := s.Reservations[id]
		if !ok {
			r.Status = "none"
		}
		out.Status[id], out.Amount[id] = r.Status, r.Amount
	}
	return out, nil
}

func requireQuint(t *testing.T) {
	t.Helper()
	if _, err := quint.Resolve(); err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") == "1" {
			t.Fatalf("Quint required: %v", err)
		}
		t.Skipf("Quint not available: %v", err)
	}
}

func intVar(s itf.State, name string) int64 { return s.Vars[name].(*big.Int).Int64() }

func anyState(tr *itf.Trace, pred func(itf.State) bool) bool {
	for _, s := range tr.States {
		if pred(s) {
			return true
		}
	}
	return false
}

func statusReached(want string) func(*itf.Trace) bool {
	return func(tr *itf.Trace) bool {
		return anyState(tr, func(s itf.State) bool {
			for _, v := range s.Vars["status"].(map[string]any) {
				if v == want {
					return true
				}
			}
			return false
		})
	}
}

// Coverage predicates: the campaign must exercise the scenarios the defects
// hide in, or a green run proves little.
var (
	committed       = statusReached("committed")
	aborted         = statusReached("aborted")
	idempotentRetry = func(tr *itf.Trace) bool {
		return anyState(tr, func(s itf.State) bool { return intVar(s, "retries") > 0 })
	}
)

func config(d transfer.Defect) mbt.Config[state] {
	return mbt.Config[state]{
		Spec:      spec,
		Invariant: "safe",
		Traces:    60,
		MaxSteps:  30,
		Seed:      "1",
		Observe:   []string{"poolA", "poolB", "status", "amount"},
		NewDriver: newDriver(d),
	}
}

// TestTransferMBT replays model traces serially, each in a synctest bubble.
func TestTransferMBT(t *testing.T) {
	cfg := config(transfer.Clean)
	cfg.Require = map[string]mbt.CoverageGate{
		"committed":       {MinTraces: 30, Pred: committed},
		"aborted":         {MinTraces: 20, Pred: aborted},
		"idempotentRetry": {MinTraces: 10, Pred: idempotentRetry},
	}
	report := mbt.Run(t, cfg)
	t.Logf("%d traces (%s): %+v", report.TracesRun, report.TotalDuration, report.Coverage)
}

// TestTransferMBTNegativeControls shows what serial replay can and cannot see.
func TestTransferMBTNegativeControls(t *testing.T) {
	requireQuint(t)
	for _, tc := range []struct {
		name   string
		defect transfer.Defect
		want   string
		why    string
	}{
		{"double commit", transfer.DefectDoubleCommit, "mismatch", "a retried commit leaves the reservation pending"},
		// Serial calls never overlap, so the lock gap is unobservable here;
		// pkg/trace catches it with real goroutines.
		{"lock gap TOCTOU", transfer.DefectLockGapTOCTOU, "conformance_passed", "needs concurrent callers"},
		// Model balances stay far below 2^64, so wraparound is unreachable;
		// only the Layer 1 proof covers the boundary.
		{"overflow kernel", transfer.DefectOverflowKernel, "conformance_passed", "needs a balance near 2^64"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			report, err := mbt.Execute(t, config(tc.defect))
			if err != nil || report.Status != tc.want {
				t.Fatalf("status = %q, %v; want %s\n%v", report.Status, err, tc.want, report.FirstMismatch)
			}
			t.Logf("%s after %d traces (%s)", report.Status, report.TracesRun, tc.why)
		})
	}
}
