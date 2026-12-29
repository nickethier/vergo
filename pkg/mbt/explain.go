package mbt

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
)

// explainFailure describes a failed replay of tr for a person.
func explainFailure(result TraceResult, tr *itf.Trace) (*conformance.Failure, []TimelineStep) {
	if m := result.Mismatch; m != nil {
		f := &conformance.Failure{Kind: conformance.FailMismatch, Fields: conformance.FieldValues(m.Diffs)}
		if result.DriverErr != nil {
			f.Message = driverMessage(result.DriverErr)
		}
		return f, conformance.MismatchTimeline(tr, m.Step)
	}
	d := result.DriverErr
	f := &conformance.Failure{Kind: conformance.FailDriver, Message: driverMessage(d)}
	switch d.Phase {
	case "step":
		if !errors.As(d.Err, new(bindError)) {
			f.Kind, f.Message = conformance.FailError, d.Err.Error()
		}
	case "panic":
		f.Kind, f.Where = conformance.FailPanic, d.where
	case "leak":
		f.Kind = conformance.FailLeak
	}
	if tr == nil {
		return f, nil
	}
	return f, conformance.Timeline(tr, d.Step)
}

func driverMessage(d *DriverFailure) string {
	switch d.Phase {
	case "step":
		return fmt.Sprintf("The test has no matching handler for this step: %v\n\nCompare the names and types in mbt.Bind with the step above.", d.Err)
	case "reset":
		return fmt.Sprintf("The driver's Reset failed: %v", d.Err)
	case "snapshot":
		return fmt.Sprintf("The driver's Snapshot failed: %v", d.Err)
	case "close":
		return fmt.Sprintf("The driver's Close failed: %v", d.Err)
	case "panic":
		return d.Err.Error()
	case "leak":
		return "A goroutine that these steps started never ends. Stop it in the driver's Close, for example by cancelling its context."
	}
	return d.Err.Error()
}

// shortFile names a file relative to wd, or by its last directory.
func shortFile(wd, file string) string {
	if rel, err := filepath.Rel(wd, file); err == nil && filepath.IsLocal(rel) {
		return filepath.ToSlash(rel)
	}
	return filepath.ToSlash(filepath.Join(filepath.Base(filepath.Dir(file)), filepath.Base(file)))
}

func explainViolation(v *quint.InvariantError, invariant string) (*conformance.Failure, []TimelineStep) {
	f := &conformance.Failure{Kind: conformance.FailModel, Message: fmt.Sprintf("The invariant %s must be true in every state of the model. Fix the model, or the invariant if this state is fine.", invariant)}
	if v.Trace == "" {
		return f, nil
	}
	tr, err := itf.ReadFile(v.Trace)
	if err != nil || len(tr.States) == 0 {
		return f, nil
	}
	return f, conformance.Timeline(tr, len(tr.States)-1)
}

func explainCoverage(report *Report) *conformance.Failure {
	var lines []string
	generated := false
	for _, gate := range report.Coverage {
		if gate.Passed {
			continue
		}
		generated = generated || gate.Scope == Generated
		if gate.Name == "transitions" && report.longest == 0 {
			lines = append(lines, "No sequence had any steps. The model allows none from its initial state.")
			continue
		}
		lines = append(lines, fmt.Sprintf("%q happened in %d of %d sequences, and the test requires %d.", gate.Name, gate.ReachedTraces, gateTotal(report, gate.Scope), gate.MinTraces))
	}
	text := strings.Join(lines, "\n")
	if generated {
		text += "\n\nMore Traces or MaxSteps in the test reach more. If that does not help, check that the model allows the step."
	}
	return &conformance.Failure{Kind: conformance.FailCoverage, Message: text}
}

func gateTotal(report *Report, scope CoverageScope) int {
	switch scope {
	case Generated:
		return report.GeneratedTraces
	case Saved:
		return report.SavedTraces
	case Unique:
		return report.UniqueTraces
	}
	return report.TracesRun
}

// panicCalls lists the calls outside this package that led to a panic. Call it
// in the deferred function that recovered.
func panicCalls() []string {
	const show = 6
	pcs := make([]uintptr, 64)
	frames := runtime.CallersFrames(pcs[:runtime.Callers(2, pcs)])
	wd, _ := os.Getwd()
	var calls []string
	panicking := false
	for {
		frame, more := frames.Next()
		name := frame.Function
		switch {
		case name == "runtime.gopanic":
			// Only the calls below the innermost panic matter.
			panicking, calls = true, nil
		case panicking && (strings.Contains(name, "/pkg/mbt.replay[") || len(calls) == show):
			return calls
		case !panicking || strings.HasPrefix(name, "runtime.") || strings.Contains(name, "/pkg/mbt.Bind[") || strings.Contains(name, "/pkg/mbt.Dispatcher."):
		default:
			calls = append(calls, fmt.Sprintf("%s:%d %s", shortFile(wd, frame.File), frame.Line, name[strings.LastIndex(name, "/")+1:]))
		}
		if !more {
			return calls
		}
	}
}
