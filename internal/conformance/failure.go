package conformance

import (
	"fmt"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/nickethier/vergo/internal/itf"
)

// Recorded is the whole message of a test that failed under vergo verify,
// which shows the Failure in the artifact instead.
const Recorded = "Vergo has recorded this failure."

// The kinds of Failure.
const (
	FailMismatch = "mismatch" // The states differ after a step.
	FailError    = "error"    // The code returned an error for a step.
	FailDriver   = "driver"   // The test around the code did not work.
	FailPanic    = "panic"    // The code or the test panicked.
	FailLeak     = "leak"     // The code left something running.
	FailStuck    = "stuck"    // A step never ended.
	FailModel    = "model"    // The model breaks its own invariant.
	FailCoverage = "coverage" // Every run matched, but too few did what the test requires.
	FailSetup    = "not_run"  // No run took place.

	// These come from recorded events.
	FailUnsafe = "unsafe"       // The model calls the state after an event unsafe.
	FailOrder  = "no_order"     // The model allows no order of the calls.
	FailBudget = "inconclusive" // There was too much to try.
)

// Failure explains why a campaign failed. The steps are in a Timeline.
type Failure struct {
	Kind    string       `json:"kind"`
	Message string       `json:"message,omitempty"`
	Where   []string     `json:"where,omitempty"` // Go calls that led to a panic, innermost first.
	Fields  []FieldValue `json:"fields,omitempty"`
	Failed  int          `json:"failed,omitempty"` // Sequences that failed, of Ran.
	Ran     int          `json:"ran,omitempty"`
}

// FieldValue is a part of the state that differs. A missing part is empty.
type FieldValue struct {
	Path  string `json:"path"`
	Model string `json:"model,omitempty"`
	Code  string `json:"code,omitempty"`
}

func FieldValues(diffs []itf.FieldDiff) []FieldValue {
	var out []FieldValue
	for _, d := range diffs {
		out = append(out, FieldValue{shortPath(d.Path), d.Want, d.Got})
	}
	return out
}

// A path can start with a qualified variable, as in ["main::x"].n.
func shortPath(path string) string {
	name, rest, ok := strings.Cut(strings.TrimPrefix(path, `["`), `"]`)
	if !ok || !strings.HasPrefix(path, `["`) || !strings.Contains(name, "::") {
		return path
	}
	return shortVar(name) + rest
}

// Headline says what went wrong in a few words.
func (f *Failure) Headline() string {
	switch f.Kind {
	case FailMismatch:
		return "the code and the model disagree"
	case FailError:
		return "the code returned an error for a step that the model allows"
	case FailDriver:
		return "the test could not run the code"
	case FailPanic:
		return "the code panicked"
	case FailLeak:
		return "the code left something running"
	case FailStuck:
		return "the code never finished"
	case FailModel:
		return "the model breaks its own invariant, so the code was not tested"
	case FailCoverage:
		return "the test did not reach everything that it requires"
	case FailUnsafe:
		return "the recorded events break the rule of the model"
	case FailOrder:
		return "the model allows no order of the recorded calls"
	case FailBudget:
		return "there were too many orders of the recorded events to try"
	}
	return "the test could not run"
}

// Next is what the person does about it.
func (f *Failure) Next() string {
	switch f.Kind {
	case FailMismatch, FailError, FailUnsafe, FailOrder:
		return "fix the code or the model"
	case FailPanic, FailLeak:
		return "fix the code"
	case FailStuck:
		return "fix the code or the test"
	case FailModel:
		return "fix the model"
	case FailCoverage:
		return "change the test or the model"
	case FailBudget:
		return "raise the limit in the test, or record fewer events"
	}
	return "fix the test"
}

// longRun is the number of steps that no longer fit on a screen with the rest.
const longRun = 15

// Text explains the failure after its headline.
func (f *Failure) Text(steps []TimelineStep) string {
	var out strings.Builder
	last := 0
	if len(steps) > 0 {
		last = steps[len(steps)-1].Step
	}
	several := f.Failed > 0 && f.Ran > 1
	switch {
	case last > longRun && f.Kind == FailMismatch && len(f.Fields) > 0:
		// The steps fill the screen, so say first what they lead to.
		if several {
			fmt.Fprintf(&out, "%d of %d sequences of steps failed. ", f.Failed, f.Ran)
		}
		d := f.Fields[0]
		more := ""
		if len(f.Fields) > 1 {
			more = ". Other parts of the state differ too"
		}
		fmt.Fprintf(&out, "After %d steps, %s is %s in the model and %s in the code%s.\n\n", last, d.Path, fieldValue(d.Model, 60), fieldValue(d.Code, 60), more)
	case several:
		fmt.Fprintf(&out, "%d of %d sequences of steps failed. This is the first:\n\n", f.Failed, f.Ran)
	}
	if len(steps) > 0 {
		mark := "failed here"
		switch f.Kind {
		case FailMismatch:
			mark = "they differ here"
		case FailModel:
			mark = "the invariant is false here"
		case FailUnsafe:
			mark = "safe is false here"
		case FailLeak:
			mark = ""
		case FailStuck:
			mark = "this step never ended"
		}
		out.WriteString(FormatTimeline(steps, mark))
		out.WriteString("\n\n")
	}
	switch f.Kind {
	case FailMismatch:
		if last == 0 {
			out.WriteString("At the start:\n")
		} else {
			fmt.Fprintf(&out, "After step %d:\n", last)
		}
		out.WriteString(fieldTable(f.Fields))
		if last == 0 {
			out.WriteString("\nThe code has to start in the model's initial state. Check Reset, and the names and types of the fields in Snapshot.")
		} else {
			out.WriteString("\nEither one can be wrong. Fix the code, or change the model if the code does what you want.")
		}
		if f.Message != "" {
			out.WriteString("\n\n" + f.Message)
		}
		if tupleAsList(f.Fields) {
			out.WriteString("\n\nSome values differ only in their brackets. The model has a tuple, written (a, b), and the code a list, [a, b]. Use itf.Tuple in Snapshot for a tuple.")
		}
	case FailError:
		fmt.Fprintf(&out, "The error: %s\n\nFix the code, or add a condition to the model if the code is right to refuse this step.", f.Message)
	default:
		out.WriteString(f.Message)
		for _, line := range f.Where {
			out.WriteString("\n  " + line)
		}
	}
	return strings.TrimRight(out.String(), "\n")
}

// tupleAsList finds a tuple of the model that Snapshot returns as a slice.
// A set lists such a pair of values as two differences.
func tupleAsList(fields []FieldValue) bool {
	lists := map[string]bool{}
	for _, f := range fields {
		if strings.HasPrefix(f.Code, "[") && strings.HasSuffix(f.Code, "]") {
			lists[f.Code[1:len(f.Code)-1]] = true
		}
	}
	return slices.ContainsFunc(fields, func(f FieldValue) bool {
		return strings.HasPrefix(f.Model, "(") && strings.HasSuffix(f.Model, ")") && lists[f.Model[1:len(f.Model)-1]]
	})
}

func fieldValue(s string, limit int) string {
	if s == "" {
		return "(none)"
	}
	return timelineText(s, limit)
}

func fieldTable(fields []FieldValue) string {
	const show = 20
	value := func(s string) string { return fieldValue(s, changeText) }
	path, model := 0, 0
	for _, f := range fields[:min(show, len(fields))] {
		path = max(path, utf8.RuneCountInString(f.Path))
		model = max(model, utf8.RuneCountInString(value(f.Model)))
	}
	var out strings.Builder
	for i, f := range fields {
		if i == show {
			fmt.Fprintf(&out, "  … and %d more\n", len(fields)-i)
			break
		}
		if model > 40 {
			fmt.Fprintf(&out, "  %s\n    model  %s\n    code   %s\n", f.Path, value(f.Model), value(f.Code))
			continue
		}
		fmt.Fprintf(&out, "  %-*s   model %-*s   code %s\n", path, f.Path, model, value(f.Model), value(f.Code))
	}
	return out.String()
}
