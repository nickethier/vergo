package mbt

import (
	"context"
	"errors"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/itf"
)

type stockState struct {
	Free int
	Held map[string]int
}

type stockDriver struct {
	Dispatcher
	state stockState
	fault string
}

func (d *stockDriver) Reset(context.Context) error {
	d.state = stockState{Free: 5, Held: map[string]int{}}
	d.Dispatcher = Actions(Bind("reserve", func(_ context.Context, in struct {
		N     int
		Order string
	}) error {
		d.reserve(in.Order, in.N)
		if d.fault == "error" {
			return errors.New("not enough")
		}
		return nil
	}))
	switch d.fault {
	case "leak":
		go func() { select {} }()
	case "unbound":
		d.Dispatcher = Actions()
	case "reset":
		return errors.New("no disk")
	}
	return nil
}

func (d *stockDriver) reserve(order string, n int) {
	if d.fault == "panic" {
		panic("boom")
	}
	d.state.Free -= n
	d.state.Held[order] = n
	if d.fault == "mismatch" {
		d.state.Held[order]++
	}
}

func (d *stockDriver) Snapshot(context.Context) (stockState, error) { return d.state, nil }
func (d *stockDriver) Close() error                                 { return nil }

func TestExplainFailure(t *testing.T) {
	const trace = `{"states":[
	  {"main::stock::free":5,"main::stock::held":{"#map":[]}},
	  {"main::stock::free":3,"main::stock::held":{"#map":[["a",2]]},"mbt::actionTaken":"reserve","mbt::nondetPicks":{"n":{"tag":"Some","value":2},"order":{"tag":"Some","value":"a"},"x":{"tag":"None","value":{"#tup":[]}}}}]}`
	const steps = "     start                      free = 5, held = {}\n  1  reserve(n: 2, order: \"a\")  free = 3, held.a = 2"
	for fault, want := range map[string]struct {
		kind string
		text []string
	}{
		"mismatch": {conformance.FailMismatch, []string{steps + "   <-- they differ here\n\nAfter step 1:\n  held.a   model 2   code 3\n"}},
		"error":    {conformance.FailError, []string{steps + "   <-- failed here", "The error: not enough"}},
		"unbound":  {conformance.FailDriver, []string{steps, `unbound action "reserve"`}},
		"reset":    {conformance.FailDriver, []string{"start:  free = 5, held = {}   <-- failed here", "Reset failed: no disk"}},
		"panic":    {conformance.FailPanic, []string{steps, "panic: boom\n  explain_test.go:", "mbt.(*stockDriver).reserve\n"}},
		"leak":     {conformance.FailLeak, []string{steps, "never ends"}},
	} {
		tr, err := itf.Parse([]byte(trace))
		if err != nil {
			t.Fatal(err)
		}
		result := replayTrace(t, "x", "", 0, tr, Config[stockState]{NewDriver: func() Driver[stockState] { return &stockDriver{fault: fault} }})
		if result.OK() {
			t.Errorf("%s: passed", fault)
			continue
		}
		f, rows := explainFailure(result, tr)
		text := f.Text(rows)
		if f.Kind != want.kind {
			t.Errorf("%s: kind %s", fault, f.Kind)
		}
		for _, part := range want.text {
			if !strings.Contains(text, part) {
				t.Errorf("%s: missing %q in\n%s", fault, part, text)
			}
		}
	}
}
