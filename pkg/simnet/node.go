package simnet

import (
	"sync"
	"time"
)

// Store models a single atomic snapshot per node. The zero value uses Go
// assignment for immutable snapshots. Use NewStore with a deep copy function
// for mutable data. Do not copy a Store after first use.
type Store[S any] struct {
	mu                sync.Mutex
	volatile, durable S
	clone             func(S) S
}

// NewStore isolates mutable snapshots at the store boundary. clone must
// also handle the zero value of S.
func NewStore[S any](clone func(S) S) *Store[S] {
	if clone == nil {
		panic("simnet: nil clone function")
	}
	return &Store[S]{clone: clone}
}

func (s *Store[S]) snapshot(v S) S {
	if s.clone != nil {
		return s.clone(v)
	}
	return v
}

// Write replaces the volatile snapshot. A crash can still discard it.
func (s *Store[S]) Write(v S) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.volatile = s.snapshot(v)
}

// Read returns the latest volatile snapshot.
func (s *Store[S]) Read() S {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.snapshot(s.volatile)
}

// Sync atomically persists the most recent write.
func (s *Store[S]) Sync() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.durable = s.volatile
}

// Durable returns the most recently synced snapshot.
func (s *Store[S]) Durable() S {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.snapshot(s.durable)
}

// Crash loses all unsynced writes. Stop and join the old node first, then
// restart with a fresh service instance reading this store. The model excludes
// torn writes, partial flushes and spontaneous persistence before Sync.
func (s *Store[S]) Crash() {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.volatile = s.durable
}

// Clock injects fixed wall-clock skew. Choose Offset within the model's bounds
// at node creation. All nodes share the bubble's elapsed time and timer rate,
// so this cannot model drift or pausing one node's clock. Use Now after a timer
// fires because time.Timer.C carries the unshifted bubble timestamp.
type Clock struct{ Offset time.Duration }

// Now returns local wall time without a process-local monotonic reading.
func (c Clock) Now() time.Time { return time.Now().Add(c.Offset).Round(0) }

// Until converts a local deadline to a duration for time.NewTimer.
func (c Clock) Until(deadline time.Time) time.Duration { return deadline.Sub(c.Now()) }
