// Package transfer implements C1: a concurrent two-phase Reserve/Commit/Abort
// ledger wrapping the pure Move(Pool, uint64) arithmetic kernel.
package transfer

import (
	"maps"
	"runtime"
	"sync"
)

// Pool matches Vergo's move profile layout so Move can be verified directly
// with `vergo check -profile move`.
type Pool struct {
	A, B uint64
}

// Move is the pure arithmetic transition kernel checked by Lean via Vergo.
func Move(p Pool, n uint64) (Pool, bool) {
	if p.A < n || n > ^uint64(0)-p.B {
		return p, false
	}
	return Pool{p.A - n, p.B + n}, true
}

// MoveWrap is the C1-M3 seeded kernel defect: omits the destination overflow check.
func MoveWrap(p Pool, n uint64) (Pool, bool) {
	if p.A < n {
		return p, false
	}
	return Pool{p.A - n, p.B + n}, true
}

// Variant selects either the clean implementation or a seeded negative control.
type Variant int

const (
	Clean Variant = iota
	// MutantLockGapTOCTOU unlocks between capacity validation and recording the reservation.
	MutantLockGapTOCTOU
	// MutantDoubleCommit forgets to reject a second Commit for an already-committed request.
	MutantDoubleCommit
	// MutantOverflowKernel swaps Move for MoveWrap (drops destination uint64 overflow check).
	MutantOverflowKernel
)

// State is a copy of the ledger's observable state.
type State struct {
	Pool      Pool
	Reserved  uint64
	Pending   map[string]uint64
	Committed map[string]bool
}

// Ledger coordinates concurrent idempotent two-phase transfers from Pool.A to Pool.B.
type Ledger struct {
	mu        sync.Mutex
	pool      Pool
	reserved  uint64
	pending   map[string]uint64
	committed map[string]bool
	variant   Variant
	moveFn    func(Pool, uint64) (Pool, bool)
}

// New creates a clean Ledger with initial balances (a, b).
func New(a, b uint64) *Ledger {
	return NewVariant(a, b, Clean)
}

// NewVariant creates a Ledger running the chosen variant (clean or seeded mutant).
func NewVariant(a, b uint64, v Variant) *Ledger {
	fn := Move
	if v == MutantOverflowKernel {
		fn = MoveWrap
	}
	return &Ledger{
		pool:      Pool{A: a, B: b},
		pending:   make(map[string]uint64),
		committed: make(map[string]bool),
		variant:   v,
		moveFn:    fn,
	}
}

// Reserve holds n units from Pool.A under request id.
// Duplicate calls for an already-pending id with the same amount are idempotent;
// calls for an already-committed id or conflicting amount return false.
func (l *Ledger) Reserve(id string, n uint64) bool {
	if id == "" || n == 0 {
		return false
	}
	l.mu.Lock()
	if prev, ok := l.pending[id]; ok {
		l.mu.Unlock()
		return prev == n
	}
	if l.committed[id] {
		l.mu.Unlock()
		return false
	}
	avail := l.pool.A - l.reserved
	if avail < n {
		l.mu.Unlock()
		return false
	}
	// Check that Pool.B + reserved + n will not overflow uint64.
	if l.variant != MutantOverflowKernel {
		if l.reserved > ^uint64(0)-l.pool.B || n > ^uint64(0)-(l.pool.B+l.reserved) {
			l.mu.Unlock()
			return false
		}
	}

	if l.variant == MutantLockGapTOCTOU {
		// Seeded defect C1-M1: release lock across a scheduling boundary without re-checking.
		l.mu.Unlock()
		runtime.Gosched()
		l.mu.Lock()
		if prev, ok := l.pending[id]; ok {
			l.mu.Unlock()
			return prev == n
		}
	}

	l.pending[id] = n
	l.reserved += n
	l.mu.Unlock()
	return true
}

// Commit applies a pending reservation using the pure Move kernel.
// Returns true iff this call transitioned id from pending to committed.
func (l *Ledger) Commit(id string) bool {
	l.mu.Lock()
	defer l.mu.Unlock()

	if l.variant == MutantDoubleCommit {
		// Seeded defect C1-M2: keeps reservation in pending after commit so a retry debits twice.
		n, ok := l.pending[id]
		if !ok {
			return false
		}
		next, ok := l.moveFn(l.pool, n)
		if !ok {
			return false
		}
		l.pool = next
		if l.reserved >= n {
			l.reserved -= n
		} else {
			l.reserved = 0
		}
		l.committed[id] = true
		return true
	}

	n, ok := l.pending[id]
	if !ok {
		return false
	}
	next, ok := l.moveFn(l.pool, n)
	if !ok {
		return false
	}
	l.pool = next
	l.reserved -= n
	delete(l.pending, id)
	l.committed[id] = true
	return true
}

// Abort releases a pending reservation without moving funds.
func (l *Ledger) Abort(id string) bool {
	l.mu.Lock()
	defer l.mu.Unlock()

	n, ok := l.pending[id]
	if !ok {
		return false
	}
	delete(l.pending, id)
	l.reserved -= n
	return true
}

// Snapshot returns a race-free copy of observable ledger state.
func (l *Ledger) Snapshot() State {
	l.mu.Lock()
	defer l.mu.Unlock()
	return State{
		Pool:      l.pool,
		Reserved:  l.reserved,
		Pending:   maps.Clone(l.pending),
		Committed: maps.Clone(l.committed),
	}
}
