package simclock

import (
	"context"
	"sync"
	"time"
)

// WithTimeout is context.WithTimeout on this clock. The context expires when
// d has passed and Fire picks its deadline. Until then the timeout is due but
// has not happened, so a reply can still win. A nonpositive d expires at once.
//
// Closing the clock does not cancel the context. Cancel its parent when the
// node stops.
func (c *Clock) WithTimeout(parent context.Context, d time.Duration) (context.Context, context.CancelFunc) {
	c.mu.Lock()
	return c.withDeadline(parent, c.wall.Add(d), d)
}

// WithDeadline is context.WithDeadline on this clock. The deadline is a wall
// time of the clock. A later Adjust does not move it.
func (c *Clock) WithDeadline(parent context.Context, deadline time.Time) (context.Context, context.CancelFunc) {
	c.mu.Lock()
	return c.withDeadline(parent, deadline, deadline.Sub(c.wall))
}

// withDeadline is called with the lock held, and releases it.
func (c *Clock) withDeadline(parent context.Context, deadline time.Time, d time.Duration) (context.Context, context.CancelFunc) {
	if parent == nil {
		c.mu.Unlock()
		panic("simclock: nil parent context")
	}
	x := &deadlineContext{Context: parent, clock: c, deadline: deadline.Round(0), done: make(chan struct{})}
	if err := parent.Err(); err != nil {
		c.mu.Unlock()
		x.finish(err)
		return x, func() {}
	}
	if d <= 0 {
		c.mu.Unlock()
		x.finish(context.DeadlineExceeded)
		return x, func() {}
	}
	x.due = uint64(c.elapsed) + uint64(d)
	// An earlier deadline of a parent on this clock ends this context too.
	// context.WithoutCancel hides the deadline of p but not p itself.
	p, ok := parent.Value(contextKey{c}).(*deadlineContext)
	if end, has := parent.Deadline(); ok && has && end.Equal(p.deadline) && p.due <= x.due {
		x.deadline, x.due = p.deadline, p.due
	} else {
		x.timer = c.newTimer(d, func() { x.finish(context.DeadlineExceeded) })
		x.timer.kind = KindContext
	}
	c.mu.Unlock()

	stop := context.AfterFunc(parent, func() { x.finish(parent.Err()) })
	x.mu.Lock()
	x.stopParent = stop
	ended := x.err != nil
	x.mu.Unlock()
	if ended {
		stop()
	}
	return x, func() { x.finish(context.Canceled) }
}

type contextKey struct{ clock *Clock }

// deadlineContext does not wrap a context of package context, because only
// that package can make one report DeadlineExceeded.
type deadlineContext struct {
	context.Context // the parent
	clock           *Clock
	deadline        time.Time
	due             uint64
	timer           *Timer
	done            chan struct{}

	mu         sync.Mutex
	err        error
	stopParent func() bool
	after      map[*func()]struct{}
}

func (x *deadlineContext) Deadline() (time.Time, bool) { return x.deadline, true }
func (x *deadlineContext) Done() <-chan struct{}       { return x.done }

func (x *deadlineContext) Err() error {
	x.mu.Lock()
	defer x.mu.Unlock()
	return x.err
}

func (x *deadlineContext) Value(key any) any {
	if key == (contextKey{x.clock}) {
		return x
	}
	return x.Context.Value(key)
}

// AfterFunc lets package context cancel the children of x without a goroutine
// for each of them.
func (x *deadlineContext) AfterFunc(f func()) (stop func() bool) {
	x.mu.Lock()
	defer x.mu.Unlock()
	if x.err != nil {
		go f()
		return func() bool { return false }
	}
	if x.after == nil {
		x.after = make(map[*func()]struct{})
	}
	x.after[&f] = struct{}{}
	return func() bool {
		x.mu.Lock()
		defer x.mu.Unlock()
		_, waiting := x.after[&f]
		delete(x.after, &f)
		return waiting
	}
}

func (x *deadlineContext) finish(err error) {
	x.mu.Lock()
	if x.err != nil {
		x.mu.Unlock()
		return
	}
	x.err = err
	close(x.done)
	after, stop := x.after, x.stopParent
	x.after = nil
	x.mu.Unlock()
	if x.timer != nil {
		x.timer.Stop()
	}
	if stop != nil {
		stop()
	}
	for f := range after {
		go (*f)()
	}
}
