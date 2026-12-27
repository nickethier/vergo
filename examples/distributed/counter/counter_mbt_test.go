package counter

import (
	"context"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
	"github.com/nickethier/vergo/pkg/simnet"
)

// counterState is what the model and your code must agree on after every step.
// To leave out a variable that only the model needs, remove its field and list
// the others in Observe below.
type counterState struct {
	NextID   int
	Asked    int
	Answered itf.Set // Set[int]
	Counted  itf.Set // Set[int]
	Total    int
	Messages itf.Set // Set[{ id: int, body: Add(int) | Done(int) }]
}

// counterDriver runs the steps that the model chooses against your code.
type counterDriver struct {
	mbt.Dispatcher
	network *simnet.Router[Message]
	client  *Client
	server  *Server
}

// Reset starts a fresh service for each trace, in the state of the model's init.
func (d *counterDriver) Reset(ctx context.Context) error {
	// The network holds each message until the model delivers or loses it.
	d.network = new(simnet.Router[Message])
	d.client = NewClient(func(m Message) { d.network.Send("client", "server", m) })
	d.server = NewServer(func(m Message) { d.network.Send("server", "client", m) })
	d.Dispatcher = mbt.Actions(
		mbt.Bind("ask", func(ctx context.Context, _ struct{}) error {
			d.client.Ask()
			return nil
		}),
		mbt.Bind("retry", func(ctx context.Context, in struct {
			Request int
		}) error {
			d.client.Retry(in.Request)
			return nil
		}),
		mbt.Bind("deliver", func(ctx context.Context, in struct {
			ID int
		}) error {
			m, err := d.network.Deliver(in.ID)
			if err != nil {
				return err
			}
			if m.To == "server" {
				d.server.Receive(m.Body)
			} else {
				d.client.Receive(m.Body)
			}
			return nil
		}),
		mbt.Bind("lose", func(ctx context.Context, in struct {
			ID int
		}) error {
			return d.network.Drop(in.ID)
		}),
		mbt.Bind("duplicate", func(ctx context.Context, in struct {
			ID int
		}) error {
			_, err := d.network.Duplicate(in.ID)
			return err
		}),
	)
	return nil
}

// Snapshot reads the state from your code. Do not compute it from the actions,
// because then the test would compare the model with itself.
func (d *counterDriver) Snapshot(ctx context.Context) (counterState, error) {
	s := counterState{NextID: d.network.NextID(), Asked: d.client.asked, Total: d.server.total}
	for request := range d.client.answered {
		s.Answered.Elements = append(s.Answered.Elements, request)
	}
	for request := range d.server.counted {
		s.Counted.Elements = append(s.Counted.Elements, request)
	}
	for _, m := range d.network.Pending() {
		body := itf.Variant{Tag: "Add", Value: m.Body.Request}
		if m.Body.Done {
			body.Tag = "Done"
		}
		s.Messages.Elements = append(s.Messages.Elements, map[string]any{"id": m.ID, "body": body})
	}
	return s, nil
}

// Close stops everything that Reset or an action started.
func (d *counterDriver) Close() error { return nil }

func TestCounterMBT(t *testing.T) {
	mbt.Run(t, mbt.Config[counterState]{
		Spec: "counter.qnt", Module: "counter", Invariant: "countsOnce",
		// vergo regress add keeps the steps that found a bug here.
		RegressionsDir: "testdata/counter",
		// The seed makes every run try the same steps. Remove it to try new ones
		// each time, in a nightly job for example.
		Traces: 50, MaxSteps: 25, Seed: "1",
		NewDriver: func() mbt.Driver[counterState] { return &counterDriver{} },
		// The test fails if the model never takes one of these steps.
		Require: map[string]mbt.CoverageGate{
			"ask":       mbt.Action("ask").AtLeast(1),
			"retry":     mbt.Action("retry").AtLeast(1),
			"deliver":   mbt.Action("deliver").AtLeast(1),
			"lose":      mbt.Action("lose").AtLeast(1),
			"duplicate": mbt.Action("duplicate").AtLeast(1),
		},
	})
}
