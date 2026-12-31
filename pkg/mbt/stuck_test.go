package mbt

import (
	"context"
	"net"
	"os"
	"os/exec"
	"strings"
	"sync/atomic"
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/pkg/shared/conformance"
)

type listener struct{ net.Listener }

func (l *listener) start() { go l.serve() }

func (l *listener) serve() { _, _ = l.Accept() }

func TestExplainStuck(t *testing.T) {
	defer func(d time.Duration) { stuckAfter = d }(stuckAfter)
	stuckAfter = 200 * time.Millisecond
	t.Run("network", func(t *testing.T) {
		conn, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Skip(err)
		}
		l := &listener{conn}
		checkStuck(t, func(*testing.T) func() {
			l.start()
			return func() { l.Close() }
		}, []string{"waits for the network", "stuck_test.go:", "mbt.(*listener).serve", "started by mbt.(*listener).start"})
	})
	for _, tc := range []struct {
		name  string
		start func(t *testing.T) (release func())
		want  []string
	}{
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
		t.Run(tc.name, func(t *testing.T) { checkStuck(t, tc.start, tc.want) })
	}
}

func checkStuck(t *testing.T, start func(*testing.T) func(), want []string) {
	release := make(chan func(), 1)
	var step atomic.Int64
	step.Store(3)
	texts := make(chan string, 1)
	stop := watchSteps(&step, func(at int, stacks string) {
		f := explainStuck(stacks)
		if at != 3 {
			t.Errorf("stopped at step %d", at)
		}
		texts <- f.Text(nil)
		(<-release)()
	})
	defer stop()
	synctest.Test(t, func(t *testing.T) {
		release <- start(t)
		synctest.Wait()
	})
	text := <-texts
	for _, want := range want {
		if !strings.Contains(text, want) {
			t.Errorf("no %q in\n%s", want, text)
		}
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

// Use a fake clock for the watchdog itself so neither ordering relies on a sleep.
func TestWatchStepsStop(t *testing.T) {
	t.Run("completion first", func(t *testing.T) {
		synctest.Test(t, func(t *testing.T) {
			var step atomic.Int64
			stop := watchSteps(&step, func(int, string) { t.Error("late timeout") })
			synctest.Wait()
			stop()
			time.Sleep(2 * stuckAfter)
		})
	})
	t.Run("timeout first", func(t *testing.T) {
		synctest.Test(t, func(t *testing.T) {
			var step atomic.Int64
			started, release, stopped := make(chan struct{}), make(chan struct{}), make(chan struct{})
			stop := watchSteps(&step, func(int, string) {
				close(started)
				<-release
			})
			<-started
			go func() {
				stop()
				close(stopped)
			}()
			synctest.Wait()
			select {
			case <-stopped:
				t.Error("stop returned during the callback")
			default:
			}
			close(release)
			<-stopped
		})
	})
}

func TestWatchStepsExit(t *testing.T) {
	if os.Getenv("VERGO_TEST_STUCK_EXIT") == "1" {
		stuckAfter = 100 * time.Millisecond
		var step atomic.Int64
		stop := watchSteps(&step, func(_ int, stacks string) {
			endStuck(Report{}, false, t.Name(), explainStuck(stacks))
		})
		time.Sleep(5 * time.Second)
		stop()
		return
	}
	dir := t.TempDir()
	cmd := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestWatchStepsExit$")
	cmd.Env = append(os.Environ(), "VERGO_TEST_STUCK_EXIT=1", conformance.EnvArtifactDir+"="+dir)
	if out, err := cmd.CombinedOutput(); err == nil || cmd.ProcessState.ExitCode() != 1 {
		t.Fatalf("expected exit 1, got %v: %s", err, out)
	}
	got, err := conformance.ReadDir(dir)
	if err != nil || len(got) != 1 || got[0].Status != "driver_error" || got[0].Failure == nil || got[0].Failure.Kind != conformance.FailStuck {
		t.Fatalf("expected a stuck driver artifact, got %+v, %v", got, err)
	}
}
