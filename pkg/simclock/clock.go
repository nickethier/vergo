// Package simclock gives a test driver explicit control of per-node wall
// time, elapsed time and timer delivery. It uses no system timers or worker
// goroutines. A driver advances each node separately and chooses which
// eligible timer to fire, including when deadlines coincide.
package simclock

import (
	"cmp"
	"errors"
	"fmt"
	"math"
	"slices"
	"sync"
	"time"
)

var (
	// ErrClosed means the clock's incarnation has ended.
	ErrClosed = errors.New("simclock: closed")
	// ErrOverflow means a time change or deadline cannot be represented.
	ErrOverflow = errors.New("simclock: time out of range")
)

// Clock represents one incarnation of one node. Its zero value starts at
// the zero time. Methods are safe for concurrent use. For reproducible IDs,
// the driver must order competing registrations. Do not copy a Clock after use.
type Clock struct {
	mu             sync.Mutex
	wall           time.Time
	elapsed        time.Duration
	paused, closed bool
	done           chan struct{}
	serial         uint64
	active         map[uint64]*Timer
}

// New returns a clock starting at the given wall time with zero elapsed
// time. It strips any process-local monotonic reading.
func New(start time.Time) *Clock {
	return &Clock{wall: start.Round(0)}
}

// Now returns the local wall time, including adjustments.
func (c *Clock) Now() time.Time {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.wall
}

// Elapsed returns the time accumulated by unpaused advances.
func (c *Clock) Elapsed() time.Duration {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.elapsed
}

// Advance moves both readings forward by d. A paused clock ignores positive
// advances. Even a large advance never fires a timer. Negative advances and
// overflow leave both readings unchanged.
func (c *Clock) Advance(d time.Duration) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.closed {
		return ErrClosed
	}
	if d < 0 {
		return errors.New("simclock: negative advance")
	}
	if c.paused {
		return nil
	}
	if d > math.MaxInt64-c.elapsed {
		return ErrOverflow
	}
	if err := c.adjust(d); err != nil {
		return err
	}
	c.elapsed += d
	return nil
}

// Adjust jumps wall time by delta, even while paused. Pending timers keep
// their elapsed deadlines. Model drift by varying each node's Advance.
func (c *Clock) Adjust(delta time.Duration) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.closed {
		return ErrClosed
	}
	return c.adjust(delta)
}

func (c *Clock) adjust(d time.Duration) error {
	next := c.wall.Add(d)
	if next.Sub(c.wall) != d {
		return ErrOverflow
	}
	c.wall = next
	return nil
}

// Paused reports whether advances have been suspended.
func (c *Clock) Paused() bool {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.paused
}

// Pause freezes advances. Already eligible timers remain fireable.
func (c *Clock) Pause() {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.paused = true
}

// Resume allows future advances. Time missed while paused is discarded.
func (c *Clock) Resume() {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.paused = false
}

// Done closes when Close is called. Select on Done or another cancellation
// signal when a service could be waiting for a canceled timer.
func (c *Clock) Done() <-chan struct{} {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.doneLocked()
}

func (c *Clock) doneLocked() chan struct{} {
	if c.done == nil {
		c.done = make(chan struct{})
	}
	return c.done
}

// Close cancels pending timers and freezes time. It is idempotent.
// It neither retracts delivered ticks nor waits for callbacks that Fire
// has already committed. Timer channels stay open.
func (c *Clock) Close() error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if !c.closed {
		c.closed = true
		c.active = nil
		close(c.doneLocked())
	}
	return nil
}

// ID identifies one arming of a timer. Serial starts at one per clock.
// Generation starts at one and changes on every Reset. Record both numbers
// with the model's node and incarnation to replay a choice. Fire requires
// the original ID, which also carries the clock's private identity.
type ID struct {
	Serial, Generation uint64
	clock              *Clock
}

func (id ID) String() string { return fmt.Sprintf("%d/%d", id.Serial, id.Generation) }

// Timer is a one-shot alarm. Only Clock.Fire can deliver it. Its channel
// receives the wall time at delivery and is nil for callback timers.
// Do not copy a Timer.
type Timer struct {
	C     <-chan time.Time
	ticks chan time.Time
	fn    func()
	id    ID
	due   uint64 // elapsed + delay may exceed the largest time.Duration
	kind  Kind
	// A ticker arms itself again after each tick.
	period time.Duration
}

// NewTimer arms a timer for d units of elapsed time from now. Nonpositive
// delays are immediately eligible. Deadlines past the elapsed time horizon
// remain unreachable. On a closed clock the timer is inert.
func (c *Clock) NewTimer(d time.Duration) *Timer {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.newTimer(d, nil)
}

// AfterFunc arms a timer like NewTimer. Fire calls f synchronously after
// releasing the clock lock. A nil callback panics.
func (c *Clock) AfterFunc(d time.Duration, f func()) *Timer {
	if f == nil {
		panic("simclock: nil callback")
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.newTimer(d, f)
}

// AtFunc converts a wall deadline to an elapsed delay and arms a callback
// in one operation. Later Adjust calls do not move this deadline. For a
// deadline at or before Now it returns (nil, nil) so the caller can expire
// the operation immediately. A nil callback panics.
func (c *Clock) AtFunc(deadline time.Time, f func()) (*Timer, error) {
	if f == nil {
		panic("simclock: nil callback")
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.closed {
		return nil, ErrClosed
	}
	d := deadline.Sub(c.wall)
	if d <= 0 {
		return nil, nil
	}
	if d > math.MaxInt64-c.elapsed || !c.wall.Add(d).Equal(deadline) {
		return nil, ErrOverflow
	}
	return c.newTimer(d, f), nil
}

func (c *Clock) newTimer(d time.Duration, f func()) *Timer {
	if c.serial == math.MaxUint64 {
		panic("simclock: timer serial exhausted")
	}
	c.serial++
	t := &Timer{fn: f, id: ID{Serial: c.serial, clock: c}, kind: KindTimer}
	if f == nil {
		t.ticks = make(chan time.Time, 1)
		t.C = t.ticks
	}
	t.arm(d)
	return t
}

func (t *Timer) arm(d time.Duration) {
	t.armAt(uint64(t.id.clock.elapsed) + uint64(max(d, 0)))
}

func (t *Timer) armAt(due uint64) {
	c := t.id.clock
	if t.id.Generation == math.MaxUint64 {
		panic("simclock: timer generation exhausted")
	}
	t.id.Generation++
	if c.closed {
		return
	}
	if c.active == nil {
		c.active = make(map[uint64]*Timer)
	}
	t.due = due
	c.active[t.id.Serial] = t
}

// ID returns the timer's current handle, which becomes stale after Reset.
func (t *Timer) ID() ID {
	c := t.id.clock
	c.mu.Lock()
	defer c.mu.Unlock()
	return t.id
}

// Stop cancels the timer and discards any unread tick. It returns true if
// the timer was still awaiting Fire. A committed callback may still run.
func (t *Timer) Stop() bool {
	c := t.id.clock
	c.mu.Lock()
	defer c.mu.Unlock()
	return t.stop()
}

func (t *Timer) stop() bool {
	c := t.id.clock
	active := c.active[t.id.Serial] == t
	delete(c.active, t.id.Serial)
	select {
	case <-t.ticks:
	default:
	}
	return active
}

// Reset discards any unread tick and schedules a fresh generation with
// delay d. It reports whether the previous generation was awaiting Fire.
// After clock closure the timer stays inert.
func (t *Timer) Reset(d time.Duration) bool {
	c := t.id.clock
	c.mu.Lock()
	defer c.mu.Unlock()
	active := t.stop()
	t.arm(d)
	return active
}

// Deadline returns the elapsed deadline of an active timer, even if
// already due. It returns false for stale, foreign or inactive IDs and
// for deadlines beyond the representable elapsed time horizon.
func (c *Clock) Deadline(id ID) (time.Duration, bool) {
	c.mu.Lock()
	defer c.mu.Unlock()
	t := c.active[id.Serial]
	if t == nil || t.id != id || t.due > math.MaxInt64 {
		return 0, false
	}
	return time.Duration(t.due), true
}

// Eligible returns a snapshot of all due IDs ordered by serial number.
func (c *Clock) Eligible() []ID {
	c.mu.Lock()
	defer c.mu.Unlock()
	var ids []ID
	for _, t := range c.active {
		if t.due <= uint64(c.elapsed) {
			ids = append(ids, t.id)
		}
	}
	slices.SortFunc(ids, func(a, b ID) int { return cmp.Compare(a.Serial, b.Serial) })
	return ids
}

// Fire commits one eligible timer. Early, stale and foreign IDs fail
// without taking an action. A callback may itself schedule more timers.
// To preserve the chosen ordering, finish each action before the next.
func (c *Clock) Fire(id ID) error {
	c.mu.Lock()
	if c.closed {
		c.mu.Unlock()
		return ErrClosed
	}
	t := c.active[id.Serial]
	if t == nil || t.id != id {
		c.mu.Unlock()
		return fmt.Errorf("simclock: unknown or stale timer %s", id)
	}
	if t.due > uint64(c.elapsed) {
		c.mu.Unlock()
		return fmt.Errorf("simclock: timer %s not due", id)
	}
	delete(c.active, id.Serial)
	if t.period > 0 {
		// Like time.Ticker, skip the ticks that were missed and drop this one
		// if the last has not been read.
		missed := (uint64(c.elapsed) - t.due) / uint64(t.period)
		t.armAt(t.due + (missed+1)*uint64(t.period))
		select {
		case t.ticks <- c.wall:
		default:
		}
	} else if t.fn == nil {
		t.ticks <- c.wall
	}
	c.mu.Unlock()
	if t.fn != nil {
		t.fn()
	}
	return nil
}
