// Package transfer is a two-phase ledger that moves funds from pool A to pool B.
//
// It is a verification showcase with one claim per layer:
//
//   - Layer 1 (Lean): Move, the pure kernel that applies one transfer, is
//     proved exact for every uint64 input, including the overflow boundary.
//   - Layer 2 (Quint): the reserve/commit/abort protocol conserves funds and
//     commits each reservation once.
//   - Layer 3 (Go): the mutex-protected Ledger refines that protocol, serially
//     (pkg/mbt) and under real goroutine interleavings (pkg/trace).
package transfer

import (
	"runtime"
	"sync"
)

// Pool holds two uint64 balances.
type Pool struct {
	A, B uint64
}

// Move transfers n from A to B. It rejects the request and returns p unchanged
// when A holds less than n or B cannot represent the result.
func Move(p Pool, n uint64) (Pool, bool) {
	if p.A < n || n > ^uint64(0)-p.B {
		return p, false
	}
	return Pool{p.A - n, p.B + n}, true
}

// MoveWrap is Move without the destination overflow guard: B silently wraps
// around. It exists so the proof of Move can be shown to reject it.
func MoveWrap(p Pool, n uint64) (Pool, bool) {
	if p.A < n {
		return p, false
	}
	return Pool{p.A - n, p.B + n}, true
}

// Defect selects a correct ledger or a deliberately broken one. Each defect is
// invisible to some layers, so tests can show which layer catches which bug.
type Defect int

const (
	// Clean is the correct ledger.
	Clean Defect = iota
	// DefectLockGapTOCTOU releases the lock between checking that a reservation
	// fits and recording it, so concurrent reservations can oversubscribe A.
	DefectLockGapTOCTOU
	// DefectDoubleCommit leaves a committed reservation pending, so retrying
	// Commit debits A a second time.
	DefectDoubleCommit
	// DefectOverflowKernel commits through MoveWrap and does not check at
	// reservation time that B can hold the amount.
	DefectOverflowKernel
)

// Reservation states.
const (
	Pending   = "pending"
	Committed = "committed"
	Aborted   = "aborted"
)

// Reservation is an amount set aside in A for a later transfer.
type Reservation struct {
	Amount uint64
	Status string
}

// State is a copy of the ledger's balances and reservations.
type State struct {
	Pool         Pool
	Reservations map[string]Reservation
}

// Ledger reserves funds in A and then commits them to B or aborts. Reservation
// ids are single use. Commit and Abort are idempotent: repeating the call that
// settled a reservation succeeds and changes nothing.
type Ledger struct {
	defect Defect

	mu   sync.Mutex
	pool Pool
	res  map[string]Reservation
}

// New returns a correct ledger holding a in A and b in B.
func New(a, b uint64) *Ledger { return NewDefect(a, b, Clean) }

// NewDefect returns a ledger with the given defect.
func NewDefect(a, b uint64, d Defect) *Ledger {
	return &Ledger{defect: d, pool: Pool{a, b}, res: map[string]Reservation{}}
}

// reserved sums the pending reservations. The caller holds l.mu.
func (l *Ledger) reserved() uint64 {
	var total uint64
	for _, r := range l.res {
		if r.Status == Pending {
			total += r.Amount
		}
	}
	return total
}

// admits reports whether n fits beside the pending reservations: A can fund
// them all and B can still hold them all once committed. The caller holds l.mu.
func (l *Ledger) admits(id string, n uint64) bool {
	if _, used := l.res[id]; used || n == 0 {
		return false
	}
	reserved := l.reserved()
	if reserved > l.pool.A || n > l.pool.A-reserved {
		return false
	}
	if l.defect == DefectOverflowKernel {
		return true
	}
	room := ^uint64(0) - l.pool.B
	return reserved <= room && n <= room-reserved
}

// Reserve sets n aside in A under a new id.
func (l *Ledger) Reserve(id string, n uint64) bool {
	l.mu.Lock()
	defer l.mu.Unlock()
	if !l.admits(id, n) {
		return false
	}
	if l.defect == DefectLockGapTOCTOU {
		// The check above is stale once the lock is released.
		l.mu.Unlock()
		runtime.Gosched()
		l.mu.Lock()
	}
	l.res[id] = Reservation{Amount: n, Status: Pending}
	return true
}

// Commit moves a pending reservation from A to B.
func (l *Ledger) Commit(id string) bool {
	l.mu.Lock()
	defer l.mu.Unlock()
	r, ok := l.res[id]
	switch {
	case !ok:
		return false
	case r.Status == Committed:
		return true
	case r.Status != Pending:
		return false
	}
	move := Move
	if l.defect == DefectOverflowKernel {
		move = MoveWrap
	}
	next, ok := move(l.pool, r.Amount)
	if !ok {
		return false
	}
	l.pool = next
	if l.defect != DefectDoubleCommit {
		r.Status = Committed
		l.res[id] = r
	}
	return true
}

// Abort releases a pending reservation.
func (l *Ledger) Abort(id string) bool {
	l.mu.Lock()
	defer l.mu.Unlock()
	r, ok := l.res[id]
	switch {
	case !ok:
		return false
	case r.Status == Aborted:
		return true
	case r.Status != Pending:
		return false
	}
	r.Status = Aborted
	l.res[id] = r
	return true
}

// Snapshot returns a copy of the ledger state.
func (l *Ledger) Snapshot() State {
	l.mu.Lock()
	defer l.mu.Unlock()
	res := make(map[string]Reservation, len(l.res))
	for id, r := range l.res {
		res[id] = r
	}
	return State{Pool: l.pool, Reservations: res}
}
