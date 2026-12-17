// Package trace validates concurrent Go executions against a Quint protocol.
//
// A Recorder timestamps real calls with a single atomic counter. Execute
// segments the recorded operations at quiescent points and asks Quint to
// search for a linearization of each segment that the protocol's transition
// relation accepts.
//
// For distributed logs, Monitor and MonitorFile check a deterministic Quint
// safety monitor over a causal merge of per-node observations. They require
// no synchronized clock or shared atomic counter.
package trace

import (
	"slices"
	"sync"
	"sync/atomic"
	"time"
)

// Event is one protocol event: a Quint variant constructor name and its payload.
// A nil Value renders as the bare constructor.
type Event struct {
	Tag   string
	Value any
}

// Op is an Event with the real-time interval of the call that produced it.
// Events recorded by one Begin share Invoke and Return; their IDs give the
// order in which the call produced them.
type Op struct {
	ID     int
	Invoke int64
	Return int64
	Event  Event
}

// Recorder collects Ops from concurrent goroutines. It is safe for concurrent use.
//
// Invoke and Return stamps come from one atomic counter. Atomic operations
// add happens-before edges between goroutines, which can hide data races that
// an uninstrumented run would expose. Keep a plain `go test -race` test of the
// same code next to trace validation; trace validation checks linearizability,
// not memory-model correctness.
type Recorder struct {
	clock atomic.Int64
	open  atomic.Int64
	mu    sync.Mutex
	ops   []Op
}

// NewRecorder returns an empty Recorder.
func NewRecorder() *Recorder { return &Recorder{} }

// Open reports the number of Begin calls whose end function has not yet run.
func (r *Recorder) Open() int64 { return r.open.Load() }

// Begin stamps the invocation of a call. The returned end function stamps the
// return and records events for the call; call it right after the call
// returns. Only the first call to end records anything.
func (r *Recorder) Begin() func(events ...Event) {
	invoke := r.clock.Add(1)
	r.open.Add(1)
	var once sync.Once
	return func(events ...Event) {
		once.Do(func() {
			ret := r.clock.Add(1)
			r.open.Add(-1)
			r.mu.Lock()
			defer r.mu.Unlock()
			for _, ev := range events {
				r.ops = append(r.ops, Op{ID: len(r.ops) + 1, Invoke: invoke, Return: ret, Event: ev})
			}
		})
	}
}

// Record records ev as an atomic event with no real-time extent.
func (r *Recorder) Record(ev Event) {
	r.Begin()(ev)
}

// Do runs fn and records the event it returns over the call's interval.
func (r *Recorder) Do(fn func() Event) {
	end := r.Begin()
	end(fn())
}

// Concurrently runs each fn in its own goroutine and waits for all of them.
func (r *Recorder) Concurrently(fns ...func()) {
	var wg sync.WaitGroup
	wg.Add(len(fns))
	for _, fn := range fns {
		go func() {
			defer wg.Done()
			fn()
		}()
	}
	wg.Wait()
}

// Watchdog runs fn and records its event. If fn has not returned after
// timeout, Watchdog records pending over the interval covering the wait and
// reports true, so a hung call becomes an event the protocol should reject
// rather than a deadlocked test. The abandoned fn keeps running and its late
// result is discarded.
func (r *Recorder) Watchdog(timeout time.Duration, fn func() Event, pending Event) (timedOut bool) {
	end := r.Begin()
	var settled atomic.Bool
	done := make(chan struct{})
	go func() {
		defer close(done)
		ev := fn()
		if settled.CompareAndSwap(false, true) {
			end(ev)
		}
	}()
	timer := time.NewTimer(timeout)
	defer timer.Stop()
	select {
	case <-done:
		return false
	case <-timer.C:
		if settled.CompareAndSwap(false, true) {
			end(pending)
			return true
		}
		<-done // fn finished at the deadline and already recorded its event
		return false
	}
}

// Ops returns a snapshot of the recorded operations in recording order.
func (r *Recorder) Ops() []Op {
	r.mu.Lock()
	defer r.mu.Unlock()
	return slices.Clone(r.ops)
}
