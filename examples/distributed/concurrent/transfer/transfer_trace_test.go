package transfer_test

import (
	"fmt"
	"sync"
	"testing"

	"github.com/nickethier/vergo/examples/distributed/concurrent/transfer"
	"github.com/nickethier/vergo/pkg/trace"
)

const traceSpec = "verify/ledger_trace.qnt"

// Event payloads; field names match the Event type in verify/ledger_trace.qnt.
type (
	reserveEvent struct {
		ID string `json:"id"`
		N  uint64 `json:"n"`
		OK bool   `json:"ok"`
	}
	settleEvent struct {
		ID string `json:"id"`
		OK bool   `json:"ok"`
	}
	balancesEvent struct {
		A uint64 `json:"a"`
		B uint64 `json:"b"`
	}
)

// recorded wraps a Ledger so every call is recorded with its real-time interval.
type recorded struct {
	rec *trace.Recorder
	l   *transfer.Ledger
}

func (r recorded) Reserve(id string, n uint64) bool {
	ok := false
	r.rec.Do(func() trace.Event {
		ok = r.l.Reserve(id, n)
		return trace.Event{Tag: "Reserve", Value: reserveEvent{id, n, ok}}
	})
	return ok
}

func (r recorded) Commit(id string) bool {
	ok := false
	r.rec.Do(func() trace.Event {
		ok = r.l.Commit(id)
		return trace.Event{Tag: "Commit", Value: settleEvent{id, ok}}
	})
	return ok
}

func (r recorded) Abort(id string) bool {
	ok := false
	r.rec.Do(func() trace.Event {
		ok = r.l.Abort(id)
		return trace.Event{Tag: "Abort", Value: settleEvent{id, ok}}
	})
	return ok
}

func (r recorded) Balances() {
	r.rec.Do(func() trace.Event {
		p := r.l.Snapshot().Pool
		return trace.Event{Tag: "Balances", Value: balancesEvent{p.A, p.B}}
	})
}

// contend runs rounds in which workers race to reserve more than A can fund.
// At most one can win a round; the winner settles, so the next round starts
// from comparable balances. Rounds are quiescent, so each is its own segment.
func contend(r recorded, rounds, workers int) {
	for round := range rounds {
		var ready sync.WaitGroup
		ready.Add(workers)
		start := make(chan struct{})
		wins := make(chan string, workers)
		fns := make([]func(), workers)
		for w := range fns {
			id := fmt.Sprintf("round%d-worker%d", round, w)
			fns[w] = func() {
				ready.Done()
				<-start
				if r.Reserve(id, 4) {
					wins <- id
				}
			}
		}
		go func() {
			ready.Wait()
			close(start)
		}()
		r.rec.Concurrently(fns...)
		close(wins)
		// Abort each winning reservation so pool A stays at 6 and every round
		// genuinely contends on Reserve(id, 4) instead of draining after round 1.
		for id := range wins {
			r.Abort(id)
		}
	}
}

func newRecorded(d transfer.Defect) recorded {
	return recorded{rec: trace.NewRecorder(), l: transfer.NewDefect(initA, initB, d)}
}

func traceConfig() trace.Config { return trace.Config{Spec: traceSpec} }

// TestTransferLinearizability records real goroutines against a clean ledger.
// Run it under -race too: the detector watches the Ledger while the
// recorder's atomic clock checks linearizability, though that clock can hide
// races by adding happens-before edges. Linearizability is not memory safety.
func TestTransferLinearizability(t *testing.T) {
	r := newRecorded(transfer.Clean)

	// Mixed workload: overlapping reserves, settles, retries and balance reads.
	for round := range 6 {
		fns := make([]func(), 4)
		for w := range fns {
			id := fmt.Sprintf("mix%d-%d", round, w)
			fns[w] = func() {
				if r.Reserve(id, 1) {
					if w%2 == 0 {
						r.Commit(id)
					} else {
						r.Abort(id)
					}
					r.Commit(id)
				}
				r.Balances()
			}
		}
		r.rec.Concurrently(fns...)
	}
	contend(r, 20, 6)

	report := trace.Validate(t, r.rec, traceConfig())
	t.Logf("%d ops, %d segments, overlap %d (%s)", report.Ops, report.Segments, report.MaxObservedOverlap, report.Duration)
}

// TestTransferTraceNegativeControls shows real goroutine histories catching
// defects that serial replay misses or reports only indirectly.
func TestTransferTraceNegativeControls(t *testing.T) {
	requireQuint(t)
	for _, tc := range []struct {
		name     string
		defect   transfer.Defect
		workload func(recorded)
	}{
		{"lock gap TOCTOU", transfer.DefectLockGapTOCTOU, func(r recorded) { contend(r, 20, 6) }},
		{"double commit", transfer.DefectDoubleCommit, func(r recorded) {
			r.Reserve("r1", 2)
			r.Commit("r1")
			r.Commit("r1") // retry debits A again
			r.Balances()
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := newRecorded(tc.defect)
			tc.workload(r)
			report, err := trace.Execute(t, r.rec, traceConfig())
			if err != nil || report.Status != trace.StatusRefuted {
				t.Fatalf("status = %q, %v; want refuted", report.Status, err)
			}
			t.Logf("refuted in segment %d of %d (%s)", report.FailingSegment, report.Segments, report.Duration)
		})
	}
}
