package simclock_test

import (
	"errors"
	"math"
	"slices"
	"sync"
	"sync/atomic"
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/pkg/simclock"
)

func check(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

func TestIndependentNodeTime(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		start := time.Now()
		a, b := simclock.New(start), simclock.New(start)
		if a.Now() != start.Round(0) {
			t.Fatal("expected local wall time")
		}
		first := a.NewTimer(10 * time.Millisecond)
		second := b.NewTimer(10 * time.Millisecond)
		ticks := make(chan time.Time, 1)
		go func() { ticks <- <-first.C }()
		a.Pause()
		check(t, a.Advance(32*time.Millisecond))
		check(t, a.Adjust(time.Hour))
		check(t, b.Advance(12*time.Millisecond))
		synctest.Wait()
		if a.Elapsed() != 0 || a.Now().Sub(start) != time.Hour || b.Elapsed() != 12*time.Millisecond {
			t.Fatal("unexpected clock readings", a.Now(), a.Elapsed(), b.Elapsed())
		}
		if len(a.Eligible()) != 0 || len(ticks) != 0 || len(second.C) != 0 || a.Fire(first.ID()) == nil {
			t.Fatal("jump or advance fired a timer")
		}
		check(t, b.Fire(second.ID()))
		if got := <-second.C; got != b.Now() {
			t.Fatal(got)
		}
		a.Resume()
		check(t, a.Advance(10*time.Millisecond))
		a.Pause()
		check(t, a.Adjust(-2*time.Hour))
		check(t, a.Fire(first.ID()))
		synctest.Wait()
		if len(ticks) != 1 || (<-ticks).Sub(start) != 10*time.Millisecond-time.Hour {
			t.Fatal("delayed fire lost local time")
		}
		if time.Since(start) != 0 {
			t.Fatal("logical time changed bubble time")
		}
	})
}

func TestDriverChoice(t *testing.T) {
	var c simclock.Clock
	var log []string
	// All are due simultaneously. Choose the second timer first.
	a := c.AfterFunc(1, func() { log = append(log, "A") })
	b := c.AfterFunc(1, func() { log = append(log, "B") })
	d := c.AfterFunc(1, func() { log = append(log, "C") })
	if a.C != nil || b.C != nil || d.C != nil {
		t.Fatal("unexpected callback channel")
	}
	check(t, c.Advance(1))
	ids := c.Eligible()
	if !slices.Equal(ids, []simclock.ID{a.ID(), b.ID(), d.ID()}) {
		t.Fatal(ids)
	}
	if ids[0].Serial != 1 || ids[0].Generation != 1 {
		t.Fatal(ids[0])
	}
	for _, i := range []int{1, 0, 2} {
		check(t, c.Fire(ids[i]))
		if c.Fire(ids[i]) == nil {
			t.Fatal("repeated fire succeeded")
		}
	}
	if !slices.Equal(log, []string{"B", "A", "C"}) || len(c.Eligible()) != 0 {
		t.Fatal(log)
	}
}

func TestResetAndStop(t *testing.T) {
	c := simclock.New(time.Time{})
	timer := c.NewTimer(-time.Second)
	old := timer.ID()
	if !timer.Reset(0) || c.Fire(old) == nil || timer.ID().Generation != old.Generation+1 || timer.ID().Serial != old.Serial {
		t.Fatal("reset failed to replace eligible handle")
	}
	check(t, c.Fire(timer.ID()))
	if timer.Reset(time.Second) || len(timer.C) != 0 {
		t.Fatal("stale tick after reset")
	}
	if !timer.Stop() || timer.Stop() || timer.Reset(0) {
		t.Fatal("wrong pending state")
	}
	check(t, c.Fire(timer.ID()))
	if timer.Stop() || len(timer.C) != 0 {
		t.Fatal("stale tick after stop")
	}
	cb := c.AfterFunc(0, func() { t.Fatal("unexpected callback") })
	if !cb.Stop() || c.Fire(cb.ID()) == nil {
		t.Fatal("stop did not revoke id")
	}
}

func TestWallDeadlineAndCallbackReentry(t *testing.T) {
	start := time.Unix(42, 0)
	c := simclock.New(start)
	calls := 0
	for _, deadline := range []time.Time{start.Add(-1), start} {
		timer, err := c.AtFunc(deadline, func() { calls++ })
		if timer != nil || err != nil || calls != 0 {
			t.Fatal("expired registration")
		}
	}
	var timer *simclock.Timer
	var err error
	timer, err = c.AtFunc(start.Add(time.Second), func() {
		calls++
		if calls == 1 {
			timer.Reset(0)
		} else {
			check(t, c.Close())
		}
	})
	check(t, err)
	old := timer.ID()
	check(t, c.Adjust(3*time.Hour))
	if c.Fire(old) == nil {
		t.Fatal("wall change moved existing deadline")
	}
	check(t, c.Advance(time.Second))
	check(t, c.Fire(old))
	if calls != 1 || c.Fire(old) == nil {
		t.Fatal("callback did not rearm")
	}
	check(t, c.Fire(timer.ID()))
	if calls != 2 || !errors.Is(c.Fire(timer.ID()), simclock.ErrClosed) {
		t.Fatal("callback did not close clock")
	}
}

func TestCloseAndRestart(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		c := simclock.New(time.Time{})
		timer := c.NewTimer(0)
		cb := c.AfterFunc(0, func() { t.Error("canceled callback executed") })
		done := make(chan struct{})
		go func() {
			defer close(done)
			select {
			case <-timer.C:
				t.Error("canceled timer fired")
			case <-c.Done():
			}
		}()
		synctest.Wait()
		id := timer.ID()
		check(t, c.Close())
		check(t, c.Close())
		<-done
		for _, err := range []error{c.Advance(1), c.Adjust(1), c.Fire(id), c.Fire(cb.ID())} {
			if !errors.Is(err, simclock.ErrClosed) {
				t.Fatal(err)
			}
		}
		if _, err := c.AtFunc(time.Time{}, func() {}); !errors.Is(err, simclock.ErrClosed) {
			t.Fatal(err)
		}
		if timer.Reset(0) || cb.Stop() || c.NewTimer(0).Stop() || len(c.Eligible()) != 0 {
			t.Fatal("resurrected closed timer")
		}
		next := simclock.New(time.Time{})
		fresh := next.NewTimer(0)
		if fresh.ID().String() != id.String() || next.Fire(id) == nil || next.Fire(simclock.ID{}) == nil {
			t.Fatal("old incarnation could fire after restart")
		}
		check(t, next.Fire(fresh.ID()))
	})
}

func TestOverflow(t *testing.T) {
	c := simclock.New(time.Time{})
	if c.Advance(-1) == nil || c.Elapsed() != 0 || !c.Now().IsZero() {
		t.Fatal("negative advance")
	}
	if _, err := c.AtFunc(c.Now().AddDate(400, 0, 0), func() {}); !errors.Is(err, simclock.ErrOverflow) {
		t.Fatal(err)
	}
	check(t, c.Advance(math.MaxInt64-1))
	c.NewTimer(math.MaxInt64)
	if _, err := c.AtFunc(c.Now().Add(2), func() {}); !errors.Is(err, simclock.ErrOverflow) {
		t.Fatal(err)
	}
	tick := c.NewTimer(1)
	check(t, c.Advance(1))
	before := c.Now()
	if !errors.Is(c.Advance(1), simclock.ErrOverflow) || c.Now() != before || c.Elapsed() != math.MaxInt64 {
		t.Fatal("elapsed wrapped")
	}
	check(t, c.Fire(tick.ID()))
	if len(c.Eligible()) != 0 {
		t.Fatal("unreachable deadline wrapped")
	}
	// A wall reading near time.Time's upper bound must not wrap either.
	last := time.Unix(math.MaxInt64-62135596800, 999999999)
	c = simclock.New(last)
	if !errors.Is(c.Adjust(1), simclock.ErrOverflow) || !errors.Is(c.Advance(1), simclock.ErrOverflow) || c.Now() != last || c.Elapsed() != 0 {
		t.Fatal("wall time wrapped")
	}
}

func TestConcurrentTimers(t *testing.T) {
	c := simclock.New(time.Time{})
	var n atomic.Int32
	timer := c.AfterFunc(0, func() { n.Add(1) })
	id := timer.ID()
	var wg sync.WaitGroup
	for range 16 {
		wg.Go(func() { _ = c.Fire(id) })
	}
	wg.Wait()
	if n.Load() != 1 {
		t.Fatalf("committed %d times", n.Load())
	}
	for range 16 {
		wg.Go(func() {
			for range 32 {
				timer.Reset(0)
				_ = c.Fire(timer.ID())
				timer.Stop()
				_ = c.Advance(1)
				_ = c.Eligible()
			}
		})
	}
	wg.Go(func() { _ = c.Close() })
	wg.Wait()
	if len(c.Eligible()) != 0 {
		t.Fatal("live timers after close")
	}
}

func TestInspect(t *testing.T) {
	c := simclock.New(time.Time{})
	c.Pause()
	if !c.Paused() {
		t.Fatal("missing pause")
	}
	c.Resume()
	if c.Paused() {
		t.Fatal("missing resume")
	}
	check(t, c.Advance(123))
	timer := c.NewTimer(5)
	id := timer.ID()
	for _, d := range []time.Duration{0, 5, 10} {
		check(t, c.Advance(d))
		if when, ok := c.Deadline(id); !ok || when != 128 {
			t.Fatal(when, ok)
		}
	}
	timer.Reset(math.MaxInt64)
	for _, bad := range []simclock.ID{id, timer.ID(), simclock.New(time.Time{}).NewTimer(0).ID()} {
		if _, ok := c.Deadline(bad); ok {
			t.Fatal("stale deadline", bad)
		}
	}
	timer.Reset(0)
	check(t, c.Fire(timer.ID()))
	if _, ok := c.Deadline(timer.ID()); ok {
		t.Fatal("inactive timer")
	}
}
