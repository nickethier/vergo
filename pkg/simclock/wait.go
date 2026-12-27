package simclock

import (
	"cmp"
	"math"
	"slices"
	"time"
)

// Kind says what waits for a deadline.
type Kind string

const (
	KindTimer   Kind = "timer" // NewTimer, AfterFunc, AtFunc and After
	KindTicker  Kind = "ticker"
	KindSleep   Kind = "sleep"
	KindContext Kind = "context"
)

// Waiting describes a deadline that has not fired.
type Waiting struct {
	ID       ID
	Kind     Kind
	Deadline time.Duration // Compare it with Elapsed.
}

// Waiting lists every deadline that has not fired, the earliest first. Use it
// to find the timers that the code under test creates itself. Deadlines beyond
// the representable elapsed time are left out, because they never fire.
func (c *Clock) Waiting() []Waiting {
	c.mu.Lock()
	defer c.mu.Unlock()
	var out []Waiting
	for _, t := range c.active {
		if t.due <= math.MaxInt64 {
			out = append(out, Waiting{t.id, t.kind, time.Duration(t.due)})
		}
	}
	slices.SortFunc(out, func(a, b Waiting) int {
		return cmp.Or(cmp.Compare(a.Deadline, b.Deadline), cmp.Compare(a.ID.Serial, b.ID.Serial))
	})
	return out
}

// After is NewTimer(d).C, for code that never stops the timer.
func (c *Clock) After(d time.Duration) <-chan time.Time { return c.NewTimer(d).C }

// Sleep blocks until d has passed on this clock and Fire picks the deadline.
// A nonpositive d returns immediately, as in time.Sleep. Closing the clock
// also ends the sleep, so a loop around Sleep needs a way to stop of its own.
func (c *Clock) Sleep(d time.Duration) {
	if d <= 0 {
		return
	}
	c.mu.Lock()
	t := c.newTimer(d, nil)
	t.kind = KindSleep
	done := c.doneLocked()
	c.mu.Unlock()
	select {
	case <-t.C:
	case <-done:
	}
}

// Ticker sends the local wall time at intervals. Each tick needs its own Fire.
// Do not copy a Ticker.
type Ticker struct {
	C <-chan time.Time
	t *Timer
}

// NewTicker panics if d is not positive, as time.NewTicker does. After a long
// Advance only one tick is due, and the next comes at the following multiple
// of d. A tick is lost if the one before it has not been read.
func (c *Clock) NewTicker(d time.Duration) *Ticker {
	checkPeriod(d)
	c.mu.Lock()
	defer c.mu.Unlock()
	t := c.newTimer(d, nil)
	t.kind, t.period = KindTicker, d
	return &Ticker{C: t.C, t: t}
}

func checkPeriod(d time.Duration) {
	if d <= 0 {
		panic("simclock: nonpositive ticker interval")
	}
}

// ID returns the handle of the next tick. It changes with every tick.
func (t *Ticker) ID() ID { return t.t.ID() }

// Stop ends the ticks and discards an unread one. It does not close C.
func (t *Ticker) Stop() { t.t.Stop() }

// Reset starts the ticker again with a new interval, which must be positive.
// It discards an unread tick.
func (t *Ticker) Reset(d time.Duration) {
	checkPeriod(d)
	c := t.t.id.clock
	c.mu.Lock()
	defer c.mu.Unlock()
	t.t.stop()
	t.t.period = d
	t.t.arm(d)
}
