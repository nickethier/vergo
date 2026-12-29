package mbt

import (
	"context"
	"net"
	"strings"
	"sync/atomic"
	"testing"
	"testing/synctest"
	"time"
)

type listener struct{ net.Listener }

func (l *listener) start(t *testing.T) {
	var err error
	if l.Listener, err = net.Listen("tcp", "127.0.0.1:0"); err != nil {
		t.Skip(err)
	}
	go l.serve()
}

func (l *listener) serve() { _, _ = l.Accept() }

func TestExplainStuck(t *testing.T) {
	defer func(d time.Duration) { stuckAfter = d }(stuckAfter)
	stuckAfter = 200 * time.Millisecond
	for _, tc := range []struct {
		name  string
		start func(t *testing.T) (release func())
		want  []string
	}{
		{"network", func(t *testing.T) func() {
			l := new(listener)
			l.start(t)
			return func() { l.Close() }
		}, []string{"waits for the network", "stuck_test.go:", "mbt.(*listener).serve", "started by mbt.(*listener).start"}},
		{"loop", func(*testing.T) func() {
			stop := new(atomic.Bool)
			go spin(stop)
			return func() { stop.Store(true) }
		}, []string{"may loop forever", "mbt.spin"}},
		{"outside channel", func(*testing.T) func() {
			go func() { <-outside }()
			return func() { outside <- struct{}{} }
		}, []string{"made outside the test", "stuck_test.go:"}},
		{"context", func(t *testing.T) func() {
			ctx, cancel := context.WithCancel(t.Context())
			_, end := context.WithCancel(outsideContext{ctx})
			_, _ = cancel, end // the send below ends both
			return func() { outside <- struct{}{} }
		}, []string{"made outside the test", "context.(*cancelCtx).propagateCancel"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var release atomic.Pointer[func()]
			var step atomic.Int64
			step.Store(3)
			texts := make(chan string, 1)
			stop := watchSteps(&step, func(at int, stacks string) {
				f := explainStuck(stacks)
				if at != 3 {
					t.Errorf("stopped at step %d", at)
				}
				texts <- f.Text(nil)
				(*release.Load())()
			})
			defer stop()
			synctest.Test(t, func(t *testing.T) {
				f := tc.start(t)
				release.Store(&f)
				synctest.Wait()
			})
			text := <-texts
			for _, want := range tc.want {
				if !strings.Contains(text, want) {
					t.Errorf("no %q in\n%s", want, text)
				}
			}
		})
	}
}

var outside = make(chan struct{})

// outsideContext is never done, and says so with a channel of the package.
type outsideContext struct{ context.Context }

func (outsideContext) Done() <-chan struct{} { return outside }
func (outsideContext) Err() error            { return context.Canceled }
func (outsideContext) Value(any) any         { return nil }

// The endless loop is in the step, while other goroutines run too.
func TestExplainStuckStep(t *testing.T) {
	f := explainStuck(`goroutine 9 [running, synctest bubble 1]:
example.org/noise.(*Ticker).run(0x1)
	/src/noise/ticker.go:10 +0x1

goroutine 8 [select (durable), synctest bubble 1]:
example.org/lease.(*Txn).Commit(0x1)
	/src/lease/txn.go:20 +0x1
example.org/lease_test.(*driver).Reset.func3({0x1, 0x2})
	/src/lease/lease_test.go:30 +0x1
github.com/nickethier/vergo/pkg/mbt.replay[...]({0x1, 0x2})
	/src/vergo/pkg/mbt/replay.go:40 +0x1`)
	text := f.Text(nil)
	for _, want := range []string{"The step is here:", "txn.go:20", "lease_test.go:30"} {
		if !strings.Contains(text, want) {
			t.Errorf("no %q in\n%s", want, text)
		}
	}
	if strings.Contains(text, "noise") {
		t.Errorf("shows a goroutine that has nothing to do with it:\n%s", text)
	}
}

func spin(stop *atomic.Bool) {
	for !stop.Load() {
	}
}

func TestWatchStepsEndsWithProgress(t *testing.T) {
	defer func(d time.Duration) { stuckAfter = d }(stuckAfter)
	stuckAfter = 500 * time.Millisecond
	var step atomic.Int64
	stop := watchSteps(&step, func(int, string) { t.Error("stuck") })
	for range 15 {
		time.Sleep(50 * time.Millisecond)
		step.Add(1)
	}
	stop()
}
