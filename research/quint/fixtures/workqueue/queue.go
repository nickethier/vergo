// Package workqueue implements C2: a bounded concurrent worker pool with
// context cancellation, deduplication, and draining graceful Close.
package workqueue

import (
	"context"
	"errors"
	"maps"
	"runtime"
	"sync"
)

var (
	ErrClosed    = errors.New("workqueue: closed")
	ErrDuplicate = errors.New("workqueue: duplicate job id")
)

// Job is a unit of work identified by ID.
type Job struct {
	ID string
}

// Variant selects the clean implementation or a seeded negative control.
type Variant int

const (
	Clean Variant = iota
	// MutantCancelLeak blocks Submit when the queue is full even if ctx is canceled.
	MutantCancelLeak
	// MutantDropOnClose cancels workers immediately on Close instead of draining accepted jobs.
	MutantDropOnClose
	// MutantDuplicateOnRetry checks deduplication without holding the lock across enqueue.
	MutantDuplicateOnRetry
)

// State is a race-free snapshot of observable dispatcher state.
type State struct {
	Closed    bool
	Accepted  map[string]bool
	InFlight  map[string]int
	Completed map[string]int
	Queued    int
}

// Dispatcher runs a fixed pool of worker goroutines fed by a bounded channel.
type Dispatcher struct {
	ch        chan Job
	closeCh   chan struct{}
	closeOnce sync.Once
	submitWG  sync.WaitGroup
	workerWG  sync.WaitGroup
	workerCtx context.Context
	cancelW   context.CancelFunc

	mu        sync.Mutex
	closed    bool
	seen      map[string]bool
	accepted  map[string]bool
	inFlight  map[string]int
	completed map[string]int
	variant   Variant
}

// New starts a clean Dispatcher with the given channel capacity and worker count.
func New(capacity, workers int, process func(context.Context, Job) error) *Dispatcher {
	return NewVariant(capacity, workers, process, Clean)
}

// NewVariant starts a Dispatcher running the selected variant.
func NewVariant(capacity, workers int, process func(context.Context, Job) error, v Variant) *Dispatcher {
	if capacity < 0 {
		capacity = 0
	}
	if workers <= 0 {
		workers = 1
	}
	wctx, cancel := context.WithCancel(context.Background())
	d := &Dispatcher{
		ch:        make(chan Job, capacity),
		closeCh:   make(chan struct{}),
		workerCtx: wctx,
		cancelW:   cancel,
		seen:      make(map[string]bool),
		accepted:  make(map[string]bool),
		inFlight:  make(map[string]int),
		completed: make(map[string]int),
		variant:   v,
	}
	for range workers {
		d.workerWG.Add(1)
		go d.worker(process)
	}
	return d
}

func (d *Dispatcher) worker(process func(context.Context, Job) error) {
	defer d.workerWG.Done()
	for job := range d.ch {
		if d.variant == MutantDropOnClose && d.workerCtx.Err() != nil {
			continue
		}
		d.mu.Lock()
		d.inFlight[job.ID]++
		d.mu.Unlock()

		_ = process(d.workerCtx, job)

		d.mu.Lock()
		d.inFlight[job.ID]--
		if d.inFlight[job.ID] == 0 {
			delete(d.inFlight, job.ID)
		}
		d.completed[job.ID]++
		d.mu.Unlock()
	}
}

// Submit enqueues job unless the dispatcher is closed, job.ID was already accepted,
// or ctx is canceled before buffer space becomes available.
func (d *Dispatcher) Submit(ctx context.Context, job Job) error {
	if job.ID == "" {
		return errors.New("workqueue: empty job id")
	}

	d.mu.Lock()
	if d.closed {
		d.mu.Unlock()
		return ErrClosed
	}
	if d.seen[job.ID] {
		d.mu.Unlock()
		return ErrDuplicate
	}
	if d.variant != MutantDuplicateOnRetry {
		d.seen[job.ID] = true
	}
	d.submitWG.Add(1)
	d.mu.Unlock()
	defer d.submitWG.Done()

	if d.variant == MutantDuplicateOnRetry {
		// Seeded defect C2-M3: yield after checking seen before recording acceptance.
		runtime.Gosched()
	}

	rollback := func() {
		if d.variant == MutantDuplicateOnRetry {
			return
		}
		d.mu.Lock()
		delete(d.seen, job.ID)
		d.mu.Unlock()
	}

	if d.variant == MutantCancelLeak {
		// Seeded defect C2-M1: ignores ctx.Done() while blocked on full channel.
		select {
		case d.ch <- job:
			d.markAccepted(job.ID)
			return nil
		case <-d.closeCh:
			rollback()
			return ErrClosed
		}
	}

	// Fast-path: honor already-canceled context even if buffer has space.
	if err := ctx.Err(); err != nil {
		rollback()
		return err
	}

	select {
	case d.ch <- job:
		d.markAccepted(job.ID)
		return nil
	case <-ctx.Done():
		rollback()
		return ctx.Err()
	case <-d.closeCh:
		rollback()
		return ErrClosed
	}
}

func (d *Dispatcher) markAccepted(id string) {
	d.mu.Lock()
	d.seen[id] = true
	d.accepted[id] = true
	d.mu.Unlock()
}

// Close stops accepting new jobs and waits for all accepted jobs to finish,
// unless ctx expires first.
func (d *Dispatcher) Close(ctx context.Context) error {
	d.closeOnce.Do(func() {
		d.mu.Lock()
		d.closed = true
		close(d.closeCh)
		d.mu.Unlock()

		if d.variant == MutantDropOnClose {
			// Seeded defect C2-M2: cancel worker context immediately so queued jobs drop.
			d.cancelW()
		}

		go func() {
			d.submitWG.Wait()
			close(d.ch)
		}()
	})

	done := make(chan struct{})
	go func() {
		d.workerWG.Wait()
		d.cancelW()
		close(done)
	}()

	select {
	case <-done:
		return nil
	case <-ctx.Done():
		d.cancelW()
		<-done
		return ctx.Err()
	}
}

// Snapshot returns a race-free copy of observable state.
func (d *Dispatcher) Snapshot() State {
	d.mu.Lock()
	defer d.mu.Unlock()
	return State{
		Closed:    d.closed,
		Accepted:  maps.Clone(d.accepted),
		InFlight:  maps.Clone(d.inFlight),
		Completed: maps.Clone(d.completed),
		Queued:    len(d.ch),
	}
}
