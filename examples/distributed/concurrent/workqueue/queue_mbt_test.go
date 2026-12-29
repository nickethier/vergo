package workqueue_test

import (
	"context"
	"errors"
	"fmt"
	"slices"
	"sync"
	"testing"
	"testing/synctest"

	"github.com/nickethier/vergo/examples/distributed/concurrent/workqueue"
	"github.com/nickethier/vergo/pkg/shared/quint"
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
	pending []*submission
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

type submission struct {
	key  string
	want error
	done chan error
}

func (d *driver) submit(ctx context.Context, key string, want error) {
	sub := &submission{key, want, make(chan error, 1)}
	d.pending = append(d.pending, sub)
	d.wg.Add(1)
	go func() {
		defer d.wg.Done()
		sub.done <- d.q.Submit(ctx, key)
	}()
}

// After synctest.Wait, only fresh submissions parked on a full queue
// may still be pending. A duplicate can target the same parked key.
func (d *driver) checkSubmissions(blocked []string) error {
	pending := d.pending[:0]
	for _, sub := range d.pending {
		parked := sub.want == nil && slices.Contains(blocked, sub.key)
		select {
		case got := <-sub.done:
			if parked || !errors.Is(got, sub.want) {
				return fmt.Errorf("Submit(%q) returned %v, want %v (parked=%t)", sub.key, got, sub.want, parked)
			}
		default:
			if !parked {
				return fmt.Errorf("Submit(%q) still pending, want %v", sub.key, sub.want)
			}
			pending = append(pending, sub)
		}
	}
	d.pending = pending
	return nil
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
		d.submit(ctx, key, nil)
	case "preCanceledSubmit":
		key := r.String("unusedKey")
		if r.Err() != nil {
			return r.Err()
		}
		ctx, cancel := context.WithCancel(d.ctx)
		cancel()
		d.submit(ctx, key, context.Canceled)
	case "resubmit", "lateSubmit":
		name := map[string]string{"resubmit": "dup", "lateSubmit": "late"}[action]
		key := r.String(name)
		if r.Err() != nil {
			return r.Err()
		}
		want := workqueue.ErrDuplicate
		if action == "lateSubmit" {
			want = workqueue.ErrClosed
		}
		d.submit(d.ctx, key, want)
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
		for _, sub := range d.pending {
			if sub.key == key {
				sub.want = context.Canceled
			}
		}
		d.cancels[key]()
	case "close":
		for _, sub := range d.pending {
			sub.want = workqueue.ErrClosed
		}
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
	if err := d.checkSubmissions(s.Blocked); err != nil {
		return state{}, err
	}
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
		"pre-canceled submit":     {MinTraces: 1, Pred: anyState(func(s itf.State) bool { return s.Action == "preCanceledSubmit" })},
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

func TestAlreadyCanceledSubmit(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	q := workqueue.New(t.Context(), workqueue.Config{Workers: 1, Capacity: 1, Handler: func(context.Context, string) error { return nil }})
	defer q.Close()
	for range 64 {
		if err := q.Submit(ctx, "j1"); !errors.Is(err, context.Canceled) {
			t.Fatalf("Submit = %v, want context.Canceled", err)
		}
	}
	if s := q.Snapshot(); s.Accepted != 0 || len(s.Known) != 0 || s.Canceled != 0 {
		t.Fatalf("registered canceled submit: %+v", s)
	}
}

func TestDriverRejectsWrongSubmitResult(t *testing.T) {
	for _, want := range []error{nil, workqueue.ErrDuplicate, workqueue.ErrClosed, context.Canceled} {
		done := make(chan error, 1)
		if want == nil {
			done <- workqueue.ErrDuplicate
		} else {
			done <- nil
		}
		d := driver{pending: []*submission{{"j1", want, done}}}
		if err := d.checkSubmissions(nil); err == nil {
			t.Fatalf("missed incorrect return, expected %v", want)
		}
	}
}

// Exercise the driver even when Quint isn't installed. In particular, a
// duplicate of a parked key must finish while the original stays parked.
func TestSubmitOutcomes(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		d := newDriver(workqueue.Clean)()
		if err := d.Reset(t.Context()); err != nil {
			t.Fatal(err)
		}
		defer d.Close()
		step := func(action, pick, key string) state {
			t.Helper()
			tr, err := itf.Parse([]byte(fmt.Sprintf(`{"states":[{"mbt::nondetPicks":{%q:%q}}]}`, pick, key)))
			if err != nil {
				t.Fatal(err)
			}
			if err := d.Step(t.Context(), action, tr.States[0].Picks); err != nil {
				t.Fatal(err)
			}
			synctest.Wait()
			s, err := d.Snapshot(t.Context())
			if err != nil {
				t.Fatal(err)
			}
			return s
		}
		step("preCanceledSubmit", "unusedKey", "j1")
		for _, k := range keys {
			step("submit", "fresh", k)
		}
		if s := step("resubmit", "dup", "j4"); !slices.Equal(s.Blocked, []string{"j4"}) {
			t.Fatalf("expected parked j4: %+v", s)
		}
		step("cancel", "victim", "j4")
		step("submit", "fresh", "j4")
		step("close", "", "")
		if s := step("lateSubmit", "late", "j4"); s.Canceled != 1 || s.Refused != 1 {
			t.Fatalf("unexpected withdrawals: %+v", s)
		}
	})
}
