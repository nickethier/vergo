// Package mbt replays Quint traces against a Go implementation.
package mbt

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
)

// Driver adapts an implementation to the model's actions and observed state.
// Close must stop all goroutines and work the driver started, including after a
// failed Reset or mismatched Step; under testing/synctest, leaked blocked
// goroutines cause synctest.Test to panic with a bubble deadlock after Close.
type Driver[S any] interface {
	Reset(ctx context.Context) error
	Step(ctx context.Context, action string, picks itf.Picks) error
	Snapshot(ctx context.Context) (S, error)
	Close() error
}

// Mismatch describes the first state that disagreed with the model in a trace.
type Mismatch struct {
	TraceName  string
	TraceIndex int
	Step       int
	Action     string
	Picks      itf.Picks
	Diffs      []itf.FieldDiff
}

func (m Mismatch) String() string {
	return fmt.Sprintf("trace %q (index %d), step %d, action %q, picks %s: state mismatch:\n%s", m.TraceName, m.TraceIndex, m.Step, m.Action, m.Picks, itf.FormatDiffs(m.Diffs))
}

// DriverFailure reports an implementation failure separately from state diffs.
type DriverFailure struct {
	TraceName  string
	TraceIndex int
	Step       int
	Action     string
	Picks      itf.Picks
	Phase      string
	Err        error

	where []string // Go calls that led to a panic.
}

func (f DriverFailure) String() string {
	return fmt.Sprintf("trace %q (index %d), step %d, action %q, picks %s: driver %s: %v", f.TraceName, f.TraceIndex, f.Step, f.Action, f.Picks, f.Phase, f.Err)
}

// TraceResult reports one replay. Steps counts calls to Step, including a
// failing call, but does not count Reset as a step.
type TraceResult struct {
	Name      string
	Path      string
	Index     int
	Steps     int
	Duration  time.Duration
	Mismatch  *Mismatch
	DriverErr *DriverFailure

	bound []string
}

func (r TraceResult) OK() bool { return r.Mismatch == nil && r.DriverErr == nil }

// Unannotated historical traces remain replayable without a local model.
func checkReplay[S any](t *testing.T, tr *itf.Trace, cfg Config[S]) error {
	if tr == nil {
		return nil
	}
	if _, ok := tr.Meta["vergo"]; !ok {
		return nil
	}
	var digest string
	if cfg.Spec != "" {
		var err error
		digest, _, err = quint.SpecClosureSHA256(cfg.Spec)
		if err != nil {
			return err
		}
	}
	_, err := conformance.CheckBinding(tr, replayConfig(cfg, os.Getenv(conformance.EnvTarget), t.Name(), digest))
	return err
}

// ReplayTrace replays one trace, using a fresh synctest bubble by default.
// Failures are returned without marking the test failed.
func ReplayTrace[S any](t *testing.T, name, path string, index int, tr *itf.Trace, cfg Config[S]) TraceResult {
	t.Helper()
	if err := checkReplay(t, tr, cfg); err != nil {
		return TraceResult{Name: name, Path: path, Index: index, DriverErr: &DriverFailure{
			TraceName: name, TraceIndex: index, Phase: "provenance", Err: err,
		}}
	}
	return replayTrace(t, name, path, index, tr, cfg)
}

// Internal callers already checked saved provenance against a campaign binding.
func replayTrace[S any](t *testing.T, name, path string, index int, tr *itf.Trace, cfg Config[S]) TraceResult {
	t.Helper()
	start := time.Now()
	result := TraceResult{Name: name, Path: path, Index: index}
	if cfg.DisableSynctest {
		replay(t.Context(), &result, tr, cfg, func() {})
	} else {
		replayInBubble(t, &result, tr, cfg)
	}
	result.Duration = time.Since(start)
	return result
}

// replayInBubble turns the panic of synctest about goroutines that never stop
// into a driver failure, unless the replay already failed.
func replayInBubble[S any](t *testing.T, result *TraceResult, tr *itf.Trace, cfg Config[S]) {
	defer func() {
		p := recover()
		if p == nil {
			return
		}
		if !strings.HasPrefix(fmt.Sprint(p), "deadlock: main bubble goroutine has exited") {
			panic(p)
		}
		if result.OK() {
			result.DriverErr = &DriverFailure{TraceName: result.Name, TraceIndex: result.Index, Step: result.Steps, Phase: "leak", Err: errors.New("goroutines are still blocked after Close")}
		}
	}()
	synctest.Test(t, func(bt *testing.T) {
		replay(bt.Context(), result, tr, cfg, synctest.Wait)
	})
}

func replay[S any](parent context.Context, result *TraceResult, tr *itf.Trace, cfg Config[S], wait func()) {
	ctx, cancel := context.WithCancel(parent)
	var driver Driver[S]
	var state itf.State
	var step int
	fail := func(phase string, err error) {
		if result.DriverErr != nil {
			result.DriverErr.Err = errors.Join(result.DriverErr.Err, fmt.Errorf("driver %s during cleanup: %w", phase, err))
			return
		}
		result.DriverErr = &DriverFailure{TraceName: result.Name, TraceIndex: result.Index, Step: step, Action: state.Action, Picks: state.Picks, Phase: phase, Err: err}
	}
	defer wait()
	defer func() {
		if p := recover(); p != nil {
			first := result.DriverErr == nil
			fail("panic", panicError(p))
			if first {
				result.DriverErr.where = panicCalls()
			}
		}
		// A driver may use cancellation to stop its workers before closing.
		cancel()
		if driver != nil {
			defer func() {
				if p := recover(); p != nil {
					fail("panic", fmt.Errorf("close: %w", panicError(p)))
				}
			}()
			if err := driver.Close(); err != nil {
				fail("close", err)
			}
		}
	}()

	if tr == nil || len(tr.States) == 0 {
		fail("reset", errors.New("trace has no initial state"))
		return
	}
	state = tr.States[0]
	if cfg.NewDriver == nil {
		fail("reset", errors.New("NewDriver is required"))
		return
	}
	driver = cfg.NewDriver()
	if driver == nil {
		fail("reset", errors.New("NewDriver returned a nil driver"))
		return
	}
	if err := driver.Reset(ctx); err != nil {
		fail("reset", err)
		return
	}
	if d, ok := driver.(interface{ Bound() []string }); ok {
		result.bound = d.Bound()
	}
	for step, state = range tr.States {
		if cfg.step != nil {
			cfg.step.Store(int64(step))
		}
		if step > 0 {
			result.Steps++
			if err := driver.Step(ctx, state.Action, state.Picks); err != nil {
				fail("step", err)
				return
			}
		}
		wait()
		snapshot, err := driver.Snapshot(ctx)
		if err != nil {
			fail("snapshot", err)
			return
		}
		diffs, err := itf.DiffState(state.Vars, snapshot, cfg.Observe)
		if err != nil {
			fail("snapshot", fmt.Errorf("compare snapshot: %w", err))
			return
		}
		if len(diffs) > 0 {
			result.Mismatch = &Mismatch{result.Name, result.Index, step, state.Action, state.Picks, diffs}
			return
		}
	}
}

func panicError(p any) error {
	if err, ok := p.(error); ok {
		return fmt.Errorf("panic: %w", err)
	}
	return fmt.Errorf("panic: %v", p)
}

func readTrace(path string) (itf.NamedTrace, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return itf.NamedTrace{}, err
	}
	tr, err := itf.Parse(data)
	if err != nil {
		return itf.NamedTrace{}, err
	}
	return itf.NamedTrace{Name: strings.TrimSuffix(filepath.Base(path), ".itf.json"), Path: path, SHA256: fmt.Sprintf("%x", sha256.Sum256(data)), Trace: tr}, nil
}

// ReplayFile reads and replays a saved trace. File errors are returned
// separately from conformance and driver failures.
func ReplayFile[S any](t *testing.T, path string, cfg Config[S]) (TraceResult, error) {
	t.Helper()
	tr, err := readTrace(path)
	if err != nil {
		return TraceResult{}, err
	}
	if err := checkReplay(t, tr.Trace, cfg); err != nil {
		return TraceResult{}, err
	}
	return replayTrace(t, tr.Name, tr.Path, 0, tr.Trace, cfg), nil
}

// AssertReplayFile fails the test if the file cannot be replayed successfully.
func AssertReplayFile[S any](t *testing.T, path string, cfg Config[S]) {
	t.Helper()
	result, err := ReplayFile(t, path, cfg)
	if err != nil {
		t.Fatalf("replay MBT trace %q: %v", path, err)
	}
	if !result.OK() {
		tr, err := itf.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		f, steps := explainFailure(result, tr)
		t.Fatalf("replay of %s: %s\n\n%s", path, f.Headline(), f.Text(steps))
	}
}
