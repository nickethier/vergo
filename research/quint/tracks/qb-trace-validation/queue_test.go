package qb_test

import (
	"context"
	"errors"
	"fmt"
	"runtime"
	"testing"
	"time"

	"github.com/nickethier/vergo/research/quint/fixtures/workqueue"
	"github.com/nickethier/vergo/research/quint/tracks/qb-trace-validation/traceval"
)

// settle is how long a Submit may take to return after its ctx is canceled
// before the trace records it as still pending. It turns "never returns" into
// a finite event, i.e. a bounded-liveness check.
const settle = 300 * time.Millisecond

var queueVariants = []struct {
	name    string
	variant workqueue.Variant
	valid   bool
}{
	{"Clean", workqueue.Clean, true},
	{"MutantCancelLeak", workqueue.MutantCancelLeak, false},
	{"MutantDropOnClose", workqueue.MutantDropOnClose, false},
	{"MutantDuplicateOnRetry", workqueue.MutantDuplicateOnRetry, false},
}

func submitResult(err error) string {
	switch {
	case err == nil:
		return "ok"
	case errors.Is(err, context.Canceled):
		return "canceled"
	case errors.Is(err, workqueue.ErrDuplicate):
		return "duplicate"
	case errors.Is(err, workqueue.ErrClosed):
		return "closed"
	}
	return "unexpected:" + err.Error()
}

// queueRig wraps one Dispatcher; nothing in the SUT is modified. Start/Finish
// are emitted from the process function that the caller already supplies.
type queueRig struct {
	tr      *traceval.Trace
	d       *workqueue.Dispatcher
	started chan string // ids that entered process()
	hold    chan struct{}
	work    time.Duration
}

func newRig(tr *traceval.Trace, v workqueue.Variant, capacity, workers int, work time.Duration, gated string) *queueRig {
	r := &queueRig{tr: tr, started: make(chan string, 64), hold: make(chan struct{}), work: work}
	tr.Observe("Reset", capacity)
	r.d = workqueue.NewVariant(capacity, workers, func(_ context.Context, j workqueue.Job) error {
		tr.Observe("Start", j.ID)
		r.started <- j.ID
		if j.ID == gated {
			<-r.hold
		}
		time.Sleep(work)
		tr.Observe("Finish", j.ID)
		return nil
	}, v)
	return r
}

// submit calls Submit with a watchdog: a call that has not returned within
// patience is recorded as "pending", which no spec transition accepts. The
// abandoned goroutine is released later when Close wakes blocked submitters.
func (r *queueRig) submitWithin(ctx context.Context, id string, patience time.Duration) func() string {
	return func() string {
		pre := ctx.Err() != nil
		result := make(chan string, 1)
		go func() { result <- submitResult(r.d.Submit(ctx, workqueue.Job{ID: id})) }()
		select {
		case res := <-result:
			return traceval.Event("Submit", id, res, pre)
		case <-time.After(patience):
			return traceval.Event("Submit", id, "pending", pre)
		}
	}
}

// submit is submitWithin with a patience generous enough that only a real
// hang (not scheduling noise) can exceed it.
func (r *queueRig) submit(ctx context.Context, id string) func() string {
	return r.submitWithin(ctx, id, time.Second)
}

// closeAndSnapshot records one Close call as CloseBegin+CloseDone over the
// call's interval, then a quiescent snapshot.
func (r *queueRig) closeAndSnapshot(t *testing.T) {
	end := r.tr.Begin()
	if err := r.d.Close(context.Background()); err != nil {
		t.Fatalf("Close: %v", err)
	}
	end(traceval.Event("CloseBegin"), traceval.Event("CloseDone"))
	r.tr.Observe("Snapshot", r.d.Snapshot())
}

// cancelProbes drives the cancellation scenarios against a full queue.
//
//	blocked:     a Submit blocks on the full buffer; cancel it mid-wait
//	precanceled: Submit with an already-canceled ctx while the buffer has room
func cancelProbes(t *testing.T, tr *traceval.Trace, v workqueue.Variant, blocked, precanceled bool) {
	r := newRig(tr, v, 1, 1, 0, "running")
	ctx := context.Background()
	tr.Do(r.submit(ctx, "running"))
	<-r.started // worker is now inside process(); the buffer is empty
	if precanceled {
		dead, cancel := context.WithCancel(ctx)
		cancel()
		tr.Do(r.submit(dead, "early"))
	}
	tr.Do(r.submit(ctx, "queued")) // fills the buffer
	if blocked {
		cctx, cancel := context.WithCancel(ctx)
		time.AfterFunc(30*time.Millisecond, cancel) // after Submit is parked on the full buffer
		tr.Do(r.submitWithin(cctx, "blocked", settle))
	}
	close(r.hold)
	r.closeAndSnapshot(t)
}

// dedupRace: two submitters race on one job id.
func dedupRace(t *testing.T, tr *traceval.Trace, v workqueue.Variant) {
	ctx := context.Background()
	ranTwice := 0
	for range rounds {
		r := newRig(tr, v, 2, 1, 0, "")
		tr.Concurrently(r.submit(ctx, "retry"), r.submit(ctx, "retry"))
		r.closeAndSnapshot(t)
		if r.d.Snapshot().Completed["retry"] == 2 {
			ranTwice++
		}
	}
	t.Logf("race witness: job ran twice in %d/%d rounds", ranTwice, rounds)
}

// drainOnClose: Close must finish every accepted job, then reject late work.
func drainOnClose(t *testing.T, tr *traceval.Trace, v workqueue.Variant) {
	ctx := context.Background()
	lost := 0
	for range 4 {
		r := newRig(tr, v, 8, 1, 2*time.Millisecond, "")
		for _, id := range []string{"j1", "j2", "j3", "j4", "j5", "j6"} {
			tr.Do(r.submit(ctx, id))
		}
		r.closeAndSnapshot(t)
		tr.Do(r.submit(ctx, "late"))
		r.closeAndSnapshot(t) // Close is idempotent
		if len(r.d.Snapshot().Completed) < 6 {
			lost++
		}
	}
	t.Logf("race witness: accepted jobs dropped in %d/4 rounds", lost)
}

// closeRace: concurrent producers and two workers while Close races them.
func closeRace(t *testing.T, tr *traceval.Trace, v workqueue.Variant) {
	ctx := context.Background()
	for round := range 8 {
		r := newRig(tr, v, 2, 2, time.Millisecond, "")
		var fns []func() string
		for g := range 3 {
			for i := range 3 {
				fns = append(fns, r.submit(ctx, fmt.Sprintf("p%d-%d-%d", round, g, i)))
			}
		}
		fns = append(fns, func() string {
			end := tr.Begin()
			if err := r.d.Close(ctx); err != nil {
				t.Errorf("Close: %v", err)
			}
			end(traceval.Event("CloseBegin"), traceval.Event("CloseDone"))
			return ""
		})
		tr.Concurrently(fns...)
		r.closeAndSnapshot(t)
	}
}

func TestQueue(t *testing.T) {
	for _, tc := range queueVariants {
		t.Run(tc.name, func(t *testing.T) {
			defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(4))
			tr := new(traceval.Trace)
			dedupRace(t, tr, tc.variant)
			drainOnClose(t, tr, tc.variant)
			closeRace(t, tr, tc.variant)
			cancelProbes(t, tr, tc.variant, true, true)
			expect(t, tr, "queue", tc.valid)
		})
	}
}

// TestQueueIsolated runs one scenario per mutant, so each defect is attributed
// to the narrowest probe that can see it.
func TestQueueIsolated(t *testing.T) {
	for _, tc := range []struct {
		name     string
		variant  workqueue.Variant
		scenario func(*testing.T, *traceval.Trace, workqueue.Variant)
		valid    bool
	}{
		{"CancelLeak/blockedSubmitOnly", workqueue.MutantCancelLeak, func(t *testing.T, tr *traceval.Trace, v workqueue.Variant) { cancelProbes(t, tr, v, true, false) }, false},
		{"CancelLeak/precanceledOnly", workqueue.MutantCancelLeak, func(t *testing.T, tr *traceval.Trace, v workqueue.Variant) { cancelProbes(t, tr, v, false, true) }, false},
		{"Clean/blockedSubmitOnly", workqueue.Clean, func(t *testing.T, tr *traceval.Trace, v workqueue.Variant) { cancelProbes(t, tr, v, true, false) }, true},
		{"DropOnClose/drainOnly", workqueue.MutantDropOnClose, drainOnClose, false},
		{"DropOnClose/closeRaceOnly", workqueue.MutantDropOnClose, closeRace, false},
		{"DuplicateOnRetry/dedupOnly", workqueue.MutantDuplicateOnRetry, dedupRace, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(4))
			tr := new(traceval.Trace)
			tc.scenario(t, tr, tc.variant)
			expect(t, tr, "queue", tc.valid)
		})
	}
}
