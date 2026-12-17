package workqueue_test

import (
	"context"
	"errors"
	"fmt"
	"slices"
	"sync"
	"testing"

	"github.com/nickethier/vergo/examples/concurrent/workqueue"
	"github.com/nickethier/vergo/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
	"math/big"
	"os"
)

// Sizes must match WORKERS and CAPACITY in verify/workqueue.qnt.
const (
	workers  = 2
	capacity = 1
	spec     = "verify/workqueue.qnt"
)

var keys = []string{"j1", "j2", "j3", "j4"}

var errAttemptFailed = errors.New("attempt failed")

// state mirrors the variables of verify/workqueue.qnt.
type state struct {
	Known     itf.Set        `json:"known"`
	Blocked   []string       `json:"blocked"`
	Queued    []string       `json:"queued"`
	Running   map[string]int `json:"running"`
	Closing   bool           `json:"closing"`
	Closed    bool           `json:"closed"`
	Accepted  int64          `json:"accepted"`
	Completed int64          `json:"completed"`
	Canceled  int64          `json:"canceled"`
	Refused   int64          `json:"refused"`
	Retries   int64          `json:"retries"`
}

// driver runs the queue with real goroutines, channels and contexts. Handlers block
// on a per-key gate that the model's complete and retry actions open.
type driver struct {
	variant workqueue.Variant
	ctx     context.Context
	cancel  context.CancelFunc
	q       *workqueue.Queue
	gates   map[string]chan bool
	cancels map[string]context.CancelFunc // per blocked-capable submit
	wg      sync.WaitGroup
}

func newDriver(v workqueue.Variant) func() mbt.Driver[state] {
	return func() mbt.Driver[state] { return &driver{variant: v} }
}

func (d *driver) Reset(ctx context.Context) error {
	d.ctx, d.cancel = context.WithCancel(ctx)
	d.gates = make(map[string]chan bool, len(keys))
	d.cancels = make(map[string]context.CancelFunc)
	for _, k := range keys {
		d.gates[k] = make(chan bool, 1)
	}
	d.q = workqueue.New(d.ctx, workqueue.Config{
		Workers: workers, Capacity: capacity, Variant: d.variant,
		Handler: func(ctx context.Context, key string) error {
			select {
			case ok := <-d.gates[key]:
				if !ok {
					return errAttemptFailed
				}
				return nil
			case <-ctx.Done():
				return ctx.Err()
			}
		},
	})
	return nil
}

// Close stops every goroutine the driver started so the synctest bubble can exit,
// including goroutines a defective queue leaves parked.
func (d *driver) Close() error {
	if d.q == nil {
		return nil
	}
	d.cancel()
	d.wg.Wait()
	d.q.Close()
	return nil
}

func (d *driver) submit(ctx context.Context, key string) {
	d.wg.Add(1)
	go func() {
		defer d.wg.Done()
		_ = d.q.Submit(ctx, key) // duplicate, closed and canceled outcomes show up in the snapshot
	}()
}

func (d *driver) Step(_ context.Context, action string, picks itf.Picks) error {
	r := picks.Reader()
	switch action {
	case "submit":
		key := r.String("fresh")
		if r.Err() != nil {
			return r.Err()
		}
		ctx, cancel := context.WithCancel(d.ctx)
		d.cancels[key] = cancel
		d.submit(ctx, key)
	case "resubmit", "lateSubmit":
		name := map[string]string{"resubmit": "dup", "lateSubmit": "late"}[action]
		key := r.String(name)
		if r.Err() != nil {
			return r.Err()
		}
		d.submit(d.ctx, key)
	case "complete", "retry":
		name := map[string]string{"complete": "finisher", "retry": "failing"}[action]
		key := r.String(name)
		if r.Err() != nil {
			return r.Err()
		}
		d.gates[key] <- action == "complete"
	case "cancel":
		key := r.String("victim")
		if r.Err() != nil {
			return r.Err()
		}
		d.cancels[key]()
	case "close":
		d.wg.Add(1)
		go func() {
			defer d.wg.Done()
			d.q.Close()
		}()
	default:
		return fmt.Errorf("unknown action %q", action)
	}
	return nil
}

func (d *driver) Snapshot(context.Context) (state, error) {
	s := d.q.Snapshot()
	known := make([]any, len(s.Known))
	for i, k := range s.Known {
		known[i] = k
	}
	// The model tracks every key, so idle keys report zero running handlers.
	running := make(map[string]int, len(keys))
	for _, k := range keys {
		running[k] = s.Running[k]
	}
	return state{
		Known: itf.Set{Elements: known}, Blocked: nonNil(s.Blocked), Queued: nonNil(s.Queued),
		Running: running, Closing: s.Closing, Closed: s.Closed, Accepted: s.Accepted,
		Completed: s.Completed, Canceled: s.Canceled, Refused: s.Refused, Retries: s.Retries,
	}, nil
}

func nonNil(s []string) []string { return append([]string{}, s...) }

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

func anyState(pred func(itf.State) bool) func(*itf.Trace) bool {
	return func(tr *itf.Trace) bool { return slices.ContainsFunc(tr.States, pred) }
}

func listLen(s itf.State, name string) int { return len(s.Vars[name].([]any)) }

// Coverage predicates over replayed traces: each names a scenario one of the defects hides in.
var (
	blockedSubmit = anyState(func(s itf.State) bool { return listLen(s, "blocked") > 0 })
	canceledBlock = anyState(func(s itf.State) bool { return intVar(s, "canceled") > 0 })
	closeQueued   = anyState(func(s itf.State) bool { return s.Vars["closing"] == true && listLen(s, "queued") > 0 })
	retried       = anyState(func(s itf.State) bool { return intVar(s, "retries") > 0 })
	drainedClose  = anyState(func(s itf.State) bool { return s.Vars["closed"] == true })
)

func config(v workqueue.Variant) mbt.Config[state] {
	return mbt.Config[state]{
		Spec:      spec,
		Invariant: "safe",
		Traces:    120,
		MaxSteps:  30,
		Seed:      "1",
		NewDriver: newDriver(v),
	}
}

func TestWorkqueueMBT(t *testing.T) {
	cfg := config(workqueue.Clean)
	cfg.Require = map[string]mbt.CoverageGate{
		"blocked submit":          {MinTraces: 30, Pred: blockedSubmit},
		"canceled blocked submit": {MinTraces: 10, Pred: canceledBlock},
		"close with queued keys":  {MinTraces: 40, Pred: closeQueued},
		"retry after failure":     {MinTraces: 50, Pred: retried},
		"drained close":           {MinTraces: 20, Pred: drainedClose},
	}
	report := mbt.Run(t, cfg)
	t.Logf("%d traces (%s): %+v", report.TracesRun, report.TotalDuration, report.Coverage)
}

// Each defect must be caught, and its bubble must still exit: Execute returning at all
// shows Driver.Close stopped every goroutine the defect left behind.
func TestWorkqueueNegativeControls(t *testing.T) {
	requireQuint(t)
	for name, v := range map[string]workqueue.Variant{
		"cancel leak":        workqueue.DefectCancelLeak,
		"drop on close":      workqueue.DefectDropOnClose,
		"duplicate on retry": workqueue.DefectDuplicateOnRetry,
	} {
		t.Run(name, func(t *testing.T) {
			report, err := mbt.Execute(t, config(v))
			if err != nil || report.Status != "mismatch" {
				t.Fatalf("status = %q, %v; want mismatch\n%v", report.Status, err, report.FirstDriverErr)
			}
			t.Logf("caught after %d traces: %s", report.TracesRun, report.FirstMismatch)
		})
	}
}
