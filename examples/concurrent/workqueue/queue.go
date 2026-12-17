// Package workqueue is a bounded worker pool that deduplicates keys, honors
// submit cancellation and drains its work on Close.
package workqueue

import (
	"context"
	"errors"
	"sort"
	"sync"
)

// Variant selects clean behavior or a deliberately broken one. The defects exist
// so tests can prove that the model-based harness notices each class of bug.
type Variant int

const (
	// Clean is the correct queue.
	Clean Variant = iota
	// DefectCancelLeak keeps a key tracked after its blocked submit was canceled.
	DefectCancelLeak
	// DefectDropOnClose lets workers quit on Close and abandon queued keys.
	DefectDropOnClose
	// DefectDuplicateOnRetry starts a second concurrent execution when a handler fails.
	DefectDuplicateOnRetry
)

var (
	// ErrDuplicate means the key is already queued, running or waiting to be queued.
	ErrDuplicate = errors.New("workqueue: duplicate key")
	// ErrClosed means Close was called.
	ErrClosed = errors.New("workqueue: closed")
)

// Handler processes one key. A non-nil error makes the worker retry the key.
type Handler func(ctx context.Context, key string) error

// Config sizes the pool. Capacity is the number of keys that may wait for a worker.
type Config struct {
	Workers, Capacity int
	Handler           Handler
	Variant           Variant
}

type phase int

const (
	submitting phase = iota // Submit is parked or still sending
	queued
	running
)

// entry tracks one outstanding key. seq orders entries by when Submit began, which is
// also the order of the channel buffer and of parked senders.
type entry struct {
	phase phase
	seq   int64
}

// Snapshot is the queue state that tests compare against the model.
type Snapshot struct {
	Known     []string
	Blocked   []string // parked submitters, oldest first
	Queued    []string // oldest first
	Running   map[string]int
	Closing   bool
	Closed    bool
	Accepted  int64
	Completed int64
	Canceled  int64 // blocked submits withdrawn by their context
	Refused   int64 // blocked submits turned away by Close
	Retries   int64
}

// Queue runs submitted keys on a fixed set of workers.
type Queue struct {
	cfg  Config
	jobs chan string
	done chan struct{} // closed by Close; wakes parked submitters

	senders   sync.WaitGroup // Submit calls past the closing check
	workers   sync.WaitGroup
	closeOnce sync.Once

	mu      sync.Mutex
	known   map[string]*entry
	running map[string]int
	seq     int64
	closing bool
	closed  bool
	stats   Snapshot
}

// New starts the workers. They stop when ctx is canceled, abandoning queued keys.
func New(ctx context.Context, cfg Config) *Queue {
	q := &Queue{
		cfg:     cfg,
		jobs:    make(chan string, cfg.Capacity),
		done:    make(chan struct{}),
		known:   make(map[string]*entry),
		running: make(map[string]int),
	}
	for range cfg.Workers {
		q.workers.Add(1)
		go q.work(ctx)
	}
	return q
}

// Submit queues key, blocking while the queue is full. It returns ErrDuplicate for a key
// that is already outstanding, ErrClosed after Close, and ctx.Err() if ctx ends first.
func (q *Queue) Submit(ctx context.Context, key string) error {
	q.mu.Lock()
	if q.closing {
		q.mu.Unlock()
		return ErrClosed
	}
	if _, dup := q.known[key]; dup {
		q.mu.Unlock()
		return ErrDuplicate
	}
	if err := ctx.Err(); err != nil {
		q.mu.Unlock()
		return err
	}
	q.seq++
	e := &entry{phase: submitting, seq: q.seq}
	q.known[key] = e
	q.stats.Accepted++
	q.senders.Add(1)
	q.mu.Unlock()
	defer q.senders.Done()

	select {
	case q.jobs <- key:
		q.mu.Lock()
		// A worker may already have taken the key; only a still-parked entry becomes queued.
		if q.known[key] == e && e.phase == submitting {
			e.phase = queued
		}
		q.mu.Unlock()
		return nil
	case <-ctx.Done():
		q.withdraw(key, e, true)
		return ctx.Err()
	case <-q.done:
		q.withdraw(key, e, false)
		return ErrClosed
	}
}

// withdraw forgets a submit that never reached the queue.
func (q *Queue) withdraw(key string, e *entry, canceled bool) {
	q.mu.Lock()
	defer q.mu.Unlock()
	if !canceled {
		q.stats.Refused++
	} else {
		q.stats.Canceled++
		if q.cfg.Variant == DefectCancelLeak {
			return // the key stays tracked, so it can never be submitted again
		}
	}
	if q.known[key] == e {
		delete(q.known, key)
	}
}

// Close refuses new and parked submits, then returns after every accepted key has run.
func (q *Queue) Close() {
	q.closeOnce.Do(func() {
		q.mu.Lock()
		q.closing = true
		q.mu.Unlock()
		close(q.done)
		q.senders.Wait() // no sender can touch jobs once this returns
		close(q.jobs)
		q.workers.Wait()
		q.mu.Lock()
		q.closed = true
		q.mu.Unlock()
	})
}

func (q *Queue) work(ctx context.Context) {
	defer q.workers.Done()
	for {
		if q.cfg.Variant == DefectDropOnClose {
			// Quit as soon as Close starts, even with keys still queued.
			select {
			case <-q.done:
				return
			default:
			}
		}
		select {
		case <-ctx.Done():
			return
		case <-q.dropSignal():
			return
		case key, ok := <-q.jobs:
			if !ok { // Close finished refusing submits and the buffer is empty
				return
			}
			q.execute(ctx, key)
		}
	}
}

// dropSignal is q.done for the defect that abandons work on Close, and a channel that
// never fires otherwise: clean workers keep draining until jobs is closed and empty.
func (q *Queue) dropSignal() <-chan struct{} {
	if q.cfg.Variant == DefectDropOnClose {
		return q.done
	}
	return nil
}

func (q *Queue) execute(ctx context.Context, key string) {
	q.mu.Lock()
	q.known[key].phase = running
	q.running[key]++
	q.mu.Unlock()

	for {
		err := q.cfg.Handler(ctx, key)
		if err == nil {
			break
		}
		if ctx.Err() != nil {
			return
		}
		q.mu.Lock()
		q.stats.Retries++
		q.mu.Unlock()
		if q.cfg.Variant == DefectDuplicateOnRetry {
			q.spawnRetry(ctx, key)
		}
	}

	q.mu.Lock()
	q.running[key]--
	delete(q.known, key)
	q.stats.Completed++
	q.mu.Unlock()
}

// spawnRetry runs another attempt on a new goroutine while the original keeps going.
func (q *Queue) spawnRetry(ctx context.Context, key string) {
	q.mu.Lock()
	q.running[key]++
	q.mu.Unlock()
	q.workers.Add(1)
	go func() {
		defer q.workers.Done()
		_ = q.cfg.Handler(ctx, key)
		q.mu.Lock()
		q.running[key]--
		q.mu.Unlock()
	}()
}

// Snapshot returns a copy of the queue state.
func (q *Queue) Snapshot() Snapshot {
	q.mu.Lock()
	defer q.mu.Unlock()
	s := q.stats
	s.Closing, s.Closed = q.closing, q.closed
	s.Running = make(map[string]int, len(q.running))
	for key, n := range q.running {
		s.Running[key] = n
	}
	byPhase := map[phase][]string{}
	for key, e := range q.known {
		s.Known = append(s.Known, key)
		byPhase[e.phase] = append(byPhase[e.phase], key)
	}
	order := func(keys []string) []string {
		sort.Slice(keys, func(i, j int) bool { return q.known[keys[i]].seq < q.known[keys[j]].seq })
		return keys
	}
	s.Blocked, s.Queued = order(byPhase[submitting]), order(byPhase[queued])
	sort.Strings(s.Known)
	return s
}
