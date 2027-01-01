package deadline

import (
	"context"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

type driver struct {
	mbt.Dispatcher
	request Request
}

func (d *driver) Reset(context.Context) error {
	d.request = Request{}
	d.Dispatcher = mbt.Actions(
		mbt.Bind("submit", func(context.Context, struct{}) error {
			d.request.Submit()
			return nil
		}),
		mbt.Bind("poll", func(_ context.Context, p struct{ Busy bool }) error {
			d.request.Poll(p.Busy)
			return nil
		}),
	)
	return nil
}

func (d *driver) Snapshot(context.Context) (Request, error) { return d.request, nil }
func (d *driver) Close() error                              { return nil }

func TestDeadlineMBT(t *testing.T) {
	mbt.Run(t, mbt.Config[Request]{
		Spec: "deadline.qnt", Module: "deadline", Invariant: "timely",
		Traces: 20, MaxSteps: 9, Seed: "42",
		RegressionsDir: "regressions",
		NewDriver:      func() mbt.Driver[Request] { return &driver{} },
		Require: map[string]mbt.CoverageGate{
			"trigger":             mbt.Action("submit").AtLeast(1).In(mbt.Generated),
			"defer then complete": mbt.Consecutive("submit", "poll", "poll").AtLeast(1).In(mbt.Generated),
			"busy twice":          mbt.Transition(busyTwice).AtLeast(1).In(mbt.Generated),
		},
	})
}

// Check the exact inputs that exposed the bug, even after saving a regression.
func busyTwice(a, b itf.State) bool {
	x, _ := a.Picks.Raw("busy")
	y, _ := b.Picks.Raw("busy")
	return a.Action == "poll" && b.Action == "poll" && x == true && y == true
}
