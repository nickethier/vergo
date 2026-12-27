package simclock

import (
	"context"
	"errors"
	"fmt"
	"testing"
	"testing/synctest"
	"time"
)

func fireNext(t *testing.T, c *Clock) Waiting {
	t.Helper()
	next := c.Waiting()
	if len(next) == 0 {
		t.Fatal("nothing waits on the clock")
	}
	if d := next[0].Deadline - c.Elapsed(); d > 0 {
		if err := c.Advance(d); err != nil {
			t.Fatal(err)
		}
	}
	if err := c.Fire(next[0].ID); err != nil {
		t.Fatal(err)
	}
	return next[0]
}

func TestTicker(t *testing.T) {
	start := time.Unix(100, 0)
	c := New(start)
	tick := c.NewTicker(2 * time.Second)
	first := tick.ID()
	if w := fireNext(t, c); w.Kind != KindTicker || w.Deadline != 2*time.Second {
		t.Fatalf("first tick: %+v", w)
	}
	if got := <-tick.C; !got.Equal(start.Add(2 * time.Second)) {
		t.Fatalf("tick at %v", got)
	}
	if err := c.Fire(first); err == nil {
		t.Fatal("one handle fired twice")
	}

	// Ticks at 4 s and 6 s are both missed, and only one of them comes.
	if err := c.Advance(5 * time.Second); err != nil {
		t.Fatal(err)
	}
	if err := c.Fire(tick.ID()); err != nil {
		t.Fatal(err)
	}
	if d, ok := c.Deadline(tick.ID()); !ok || d != 8*time.Second {
		t.Fatalf("next tick at %v, %v", d, ok)
	}
	// Nobody has read the last tick, so this one is lost.
	fireNext(t, c)
	if got := <-tick.C; !got.Equal(start.Add(7 * time.Second)) {
		t.Fatalf("tick at %v", got)
	}
	select {
	case got := <-tick.C:
		t.Fatalf("extra tick at %v", got)
	default:
	}

	tick.Reset(time.Second)
	if d, _ := c.Deadline(tick.ID()); d != 9*time.Second {
		t.Fatalf("after Reset, next tick at %v", d)
	}
	fireNext(t, c)
	tick.Stop()
	select {
	case <-tick.C:
		t.Fatal("Stop left a tick")
	default:
	}
	if len(c.Waiting()) != 0 {
		t.Fatal("Stop left a deadline")
	}
	tick.Reset(time.Second)
	fireNext(t, c)
	<-tick.C

	for _, f := range []func(){func() { c.NewTicker(0) }, func() { tick.Reset(-1) }} {
		func() {
			defer func() {
				if recover() == nil {
					t.Error("accepted an interval that is not positive")
				}
			}()
			f()
		}()
	}
}

func TestSleepAndAfter(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		c := New(time.Unix(100, 0))
		c.Sleep(0)
		c.Sleep(-1)
		woke := make(chan string, 2)
		go func() { c.Sleep(time.Second); woke <- "first"; c.Sleep(time.Hour); woke <- "second" }()
		synctest.Wait()
		if err := c.Advance(2 * time.Second); err != nil {
			t.Fatal(err)
		}
		synctest.Wait()
		if len(woke) != 0 {
			t.Fatal("Advance ended the sleep without Fire")
		}
		after := c.After(time.Second)
		w := c.Waiting()
		if len(w) != 2 || w[0].Kind != KindSleep || w[1].Kind != KindTimer || w[1].Deadline != 3*time.Second {
			t.Fatalf("waiting: %+v", w)
		}
		fireNext(t, c)
		if got := <-woke; got != "first" {
			t.Fatal(got)
		}
		fireNext(t, c)
		<-after
		synctest.Wait()
		c.Close()
		if got := <-woke; got != "second" {
			t.Fatal(got)
		}
		c.Sleep(time.Hour) // A closed clock never blocks.
	})
}

func TestContextTimeout(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		start := time.Unix(100, 0)
		c := New(start)
		ctx, cancel := c.WithTimeout(t.Context(), time.Second)
		defer cancel()
		child, stop := context.WithCancel(context.WithValue(ctx, "k", "v"))
		defer stop()
		if d, ok := child.Deadline(); !ok || !d.Equal(start.Add(time.Second)) || child.Value("k") != "v" {
			t.Fatalf("deadline %v, %v", d, ok)
		}
		if err := c.Advance(time.Minute); err != nil {
			t.Fatal(err)
		}
		synctest.Wait()
		if ctx.Err() != nil {
			t.Fatal("expired without Fire")
		}
		if w := fireNext(t, c); w.Kind != KindContext {
			t.Fatalf("%+v", w)
		}
		<-child.Done()
		for _, x := range []context.Context{ctx, child} {
			if !errors.Is(x.Err(), context.DeadlineExceeded) || !errors.Is(context.Cause(x), context.DeadlineExceeded) {
				t.Fatalf("err %v, cause %v", x.Err(), context.Cause(x))
			}
		}
		late, stopLate := context.WithCancel(ctx)
		defer stopLate()
		if !errors.Is(late.Err(), context.DeadlineExceeded) {
			t.Fatal(late.Err())
		}
	})
}

func TestContextCancel(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		c := New(time.Unix(100, 0))
		ctx, cancel := c.WithTimeout(t.Context(), time.Second)
		ran := 0
		context.AfterFunc(ctx, func() { ran++ })
		if stop := context.AfterFunc(ctx, func() { ran += 10 }); !stop() {
			t.Fatal("could not stop")
		}
		cancel()
		cancel()
		synctest.Wait()
		if ctx.Err() != context.Canceled || ran != 1 || len(c.Waiting()) != 0 {
			t.Fatalf("err %v, ran %d, waiting %v", ctx.Err(), ran, c.Waiting())
		}

		cause := errors.New("the node stopped")
		parent, stopParent := context.WithCancelCause(t.Context())
		ctx, cancel = c.WithTimeout(parent, time.Second)
		defer cancel()
		stopParent(cause)
		<-ctx.Done()
		synctest.Wait()
		if ctx.Err() != context.Canceled || context.Cause(ctx) != cause || len(c.Waiting()) != 0 {
			t.Fatalf("err %v, cause %v, waiting %v", ctx.Err(), context.Cause(ctx), c.Waiting())
		}
		ctx, cancel = c.WithTimeout(parent, time.Second)
		defer cancel()
		if ctx.Err() != context.Canceled {
			t.Fatal(ctx.Err())
		}
	})
}

func TestContextDeadline(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		start := time.Unix(100, 0)
		c := New(start)
		past, cancel := c.WithDeadline(t.Context(), start)
		defer cancel()
		if past.Err() != context.DeadlineExceeded {
			t.Fatal(past.Err())
		}

		// The parent ends first, so there is only one deadline to fire.
		outer, cancel := c.WithDeadline(t.Context(), start.Add(time.Second))
		defer cancel()
		inner, cancel := c.WithTimeout(outer, time.Hour)
		defer cancel()
		if d, _ := inner.Deadline(); !d.Equal(start.Add(time.Second)) || len(c.Waiting()) != 1 {
			t.Fatalf("deadline %v, waiting %v", d, c.Waiting())
		}
		free, cancel := c.WithTimeout(context.WithoutCancel(outer), time.Hour)
		defer cancel()
		if len(c.Waiting()) != 2 {
			t.Fatal("a context without its parent's deadline needs its own")
		}
		fireNext(t, c)
		<-inner.Done()
		if inner.Err() != context.DeadlineExceeded || free.Err() != nil {
			t.Fatalf("inner %v, free %v", inner.Err(), free.Err())
		}
		fireNext(t, c)
		if free.Err() != context.DeadlineExceeded {
			t.Fatal(free.Err())
		}

		// The inner one can be shorter, and another clock is independent.
		outer, cancel = c.WithTimeout(t.Context(), time.Hour)
		defer cancel()
		short, cancel := c.WithTimeout(outer, time.Second)
		defer cancel()
		other := New(start)
		foreign, cancel := other.WithTimeout(outer, 2*time.Hour)
		defer cancel()
		fireNext(t, c)
		if short.Err() != context.DeadlineExceeded || outer.Err() != nil || len(other.Waiting()) != 1 {
			t.Fatalf("short %v, outer %v", short.Err(), outer.Err())
		}
		fireNext(t, c)
		<-foreign.Done()
	})
}

// A request with a timeout, sent again at every tick. The test decides whether
// the answer or the timeout comes first.
func ExampleClock_WithTimeout() {
	clock := New(time.Unix(0, 0))
	ctx, cancel := clock.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	retry := clock.NewTicker(2 * time.Second)
	defer retry.Stop()

	for ctx.Err() == nil {
		next := clock.Waiting()[0]
		clock.Advance(next.Deadline - clock.Elapsed())
		clock.Fire(next.ID)
		fmt.Println(clock.Elapsed(), next.Kind)
	}
	fmt.Println(ctx.Err())
	// Output:
	// 2s ticker
	// 4s ticker
	// 5s context
	// context deadline exceeded
}
