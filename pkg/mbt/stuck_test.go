package mbt

import (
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
