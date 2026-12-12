// Package traceval records real concurrent Go executions and asks Quint
// whether the observed history is permitted by a Quint specification.
//
// Recording is wrapper-only: callers wrap SUT calls with Begin/Do/Concurrently
// (or Observe for instantaneous hook events). Every operation gets an
// invocation stamp taken before the call and a response stamp taken after it
// from one atomic counter, so the recorded interval always contains the real
// call. Stamps are only ever too wide, which can hide a violation but can never
// invent one.
package traceval

import (
	"sync"
	"sync/atomic"
)

type op struct {
	inv, ret int64
	event    string // Quint expression of the spec's Event type
}

// Trace is a concurrency-safe history of operations.
type Trace struct {
	clock atomic.Int64
	mu    sync.Mutex
	ops   []op
}

// Begin stamps an invocation and returns a function that stamps the response
// and records the observed events. Use it directly for operations that finish
// on another goroutine or that may time out. A call whose effect the spec
// splits into several atomic steps (for example CloseBegin and CloseDone)
// passes all of them to end: each gets the call's whole interval.
func (t *Trace) Begin() (end func(events ...string)) {
	inv := t.clock.Add(1)
	return func(events ...string) {
		ret := t.clock.Add(1)
		t.mu.Lock()
		for _, e := range events {
			t.ops = append(t.ops, op{inv, ret, e})
		}
		t.mu.Unlock()
	}
}

// Do runs fn and records the event it returns over fn's real-time interval.
// An empty event means fn recorded its own operations and nothing is added.
func (t *Trace) Do(fn func() string) {
	end := t.Begin()
	if event := fn(); event != "" {
		end(event)
	}
}

// Observe records an instantaneous event (a hook callback or a quiescent
// snapshot). Its interval is a single stamp.
func (t *Trace) Observe(name string, args ...any) {
	stamp := t.clock.Add(1)
	t.mu.Lock()
	t.ops = append(t.ops, op{stamp, stamp, Event(name, args...)})
	t.mu.Unlock()
}

// Concurrently releases all fns from a start barrier at once and waits for
// them, recording each fn's event over its own interval.
func (t *Trace) Concurrently(fns ...func() string) {
	start := make(chan struct{})
	var wg sync.WaitGroup
	for _, fn := range fns {
		wg.Add(1)
		go func() {
			defer wg.Done()
			<-start
			t.Do(fn)
		}()
	}
	close(start)
	wg.Wait()
}

// Len reports the number of recorded operations.
func (t *Trace) Len() int {
	t.mu.Lock()
	defer t.mu.Unlock()
	return len(t.ops)
}

// sorted returns the ops ordered by invocation together with, for every op, the minimal set of ops that responded
// of ops that responded before it was invoked (the transitive reduction of
// real-time precedence). Ids are positions in the sorted slice.
func (t *Trace) sorted() ([]op, [][]int) {
	t.mu.Lock()
	ops := append([]op(nil), t.ops...)
	t.mu.Unlock()
	sortOps(ops)
	preds := make([][]int, len(ops))
	for i := range ops {
		var before []int
		for j := range ops {
			if ops[j].ret < ops[i].inv {
				before = append(before, j)
			}
		}
		for _, j := range before {
			implied := false
			for _, k := range before {
				if k != j && ops[j].ret < ops[k].inv {
					implied = true
					break
				}
			}
			if !implied {
				preds[i] = append(preds[i], j)
			}
		}
	}
	return ops, preds
}
