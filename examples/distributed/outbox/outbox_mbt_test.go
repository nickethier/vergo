package outbox

import (
	"context"
	"fmt"
	"testing"
	"time"

	"github.com/nickethier/vergo/examples/distributed/concurrent/transfer"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
	"github.com/nickethier/vergo/pkg/simnet"
)

type node struct {
	inbox chan Input
	done  chan struct{}
}

// Each incarnation owns a new inbox. A crash joins its goroutine before
// rolling back volatile writes. In-flight packets stay with the network.
type driver struct {
	mbt.Dispatcher
	defect Defect
	nodes  map[string]node
	router simnet.Router[Input]
	phase  simnet.Store[string]
	ledger simnet.Store[Ledger]
}

func (d *driver) Reset(context.Context) error {
	d.phase.Write("new")
	d.phase.Sync()
	d.ledger.Write(Ledger{Pool: transfer.Pool{A: 3}})
	d.ledger.Sync()
	d.nodes = make(map[string]node)
	d.Dispatcher = d.actions()
	d.start("c")
	d.start("w")
	return nil
}

func (d *driver) start(name string) {
	n := node{inbox: make(chan Input), done: make(chan struct{})}
	d.nodes[name] = n
	go func() {
		defer close(n.done)
		if name == "c" {
			Coordinate(n.inbox, &d.phase, func(m Input) { d.router.Send("c", "w", m) }, d.defect)
		} else {
			Work(n.inbox, &d.ledger, func(m Input) { d.router.Send("w", "c", m) }, d.defect)
		}
	}()
}

func (d *driver) stop(name string) {
	n := d.nodes[name]
	close(n.inbox)
	<-n.done
	delete(d.nodes, name)
}

func (d *driver) Close() error {
	for name := range d.nodes {
		d.stop(name)
	}
	return nil
}

func (d *driver) dispatch(name string, in Input) error {
	n, ok := d.nodes[name]
	if !ok {
		return fmt.Errorf("input to stopped node %q", name)
	}
	n.inbox <- in
	return nil // MBT waits for quiescence before reading the snapshot.
}

func (d *driver) actions() mbt.Dispatcher {
	type packet struct {
		ID int `quint:"id"`
	}
	type endpoint struct{ Node string }
	return mbt.Actions(
		mbt.Bind("submit", func(context.Context, struct{}) error { return d.dispatch("c", Submit) }),
		mbt.Bind("retry", func(context.Context, struct{}) error { return d.dispatch("c", Retry) }),
		mbt.Bind("drop", func(_ context.Context, p packet) error { return d.router.Drop(p.ID) }),
		mbt.Bind("duplicate", func(_ context.Context, p packet) error { _, err := d.router.Duplicate(p.ID); return err }),
		mbt.Bind("deliver", func(_ context.Context, p packet) error {
			e, err := d.router.Deliver(p.ID)
			if err != nil {
				return err
			}
			return d.dispatch(e.To, e.Body)
		}),
		mbt.Bind("partition", func(context.Context, struct{}) error { d.router.Partition("c", "w"); return nil }),
		mbt.Bind("heal", func(context.Context, struct{}) error { d.router.Heal("c", "w"); return nil }),
		mbt.Bind("crash", func(_ context.Context, a endpoint) error {
			if _, up := d.nodes[a.Node]; !up {
				return fmt.Errorf("invalid crash for %q", a.Node)
			}
			d.stop(a.Node)
			if a.Node == "c" {
				d.phase.Crash()
			} else {
				d.ledger.Crash()
			}
			return nil
		}),
		mbt.Bind("restart", func(_ context.Context, a endpoint) error {
			if _, up := d.nodes[a.Node]; up || (a.Node != "c" && a.Node != "w") {
				return fmt.Errorf("invalid restart for %q", a.Node)
			}
			d.start(a.Node)
			return nil
		}),
	)
}

type state struct {
	Phase          string
	Applied        bool
	PoolA, PoolB   uint64
	Down, Messages itf.Set
	Split          bool
	NextID         int
}

func (d *driver) Snapshot(context.Context) (state, error) {
	l := d.ledger.Durable()
	s := state{
		Phase: d.phase.Durable(), Applied: l.Applied, PoolA: l.Pool.A, PoolB: l.Pool.B,
		Split: d.router.Partitioned("c", "w"), NextID: d.router.NextID(),
	}
	for _, name := range []string{"c", "w"} {
		if _, up := d.nodes[name]; !up {
			s.Down.Elements = append(s.Down.Elements, name)
		}
	}
	for _, e := range d.router.Pending() {
		s.Messages.Elements = append(s.Messages.Elements, map[string]any{"id": e.ID, "body": e.Body == Ack})
	}
	return s, nil
}

func config(defect Defect) mbt.Config[state] {
	return mbt.Config[state]{
		Spec: "verify/outbox.qnt", Module: "outbox", Invariant: "safe",
		RegressionsDir: "verify/regressions", Traces: 64, MaxSteps: 30, Seed: "1",
		Observe:   []string{"phase", "applied", "poolA", "poolB", "down", "messages", "split", "nextID"},
		NewDriver: func() mbt.Driver[state] { return &driver{defect: defect} },
	}
}

// Saved regressions cannot satisfy the generation gates.
func TestOutboxMBT(t *testing.T) {
	cfg := config(Clean)
	cfg.Require = map[string]mbt.CoverageGate{
		"completed with restart":         mbt.Reaches(func(s itf.State) bool { return s.Vars["phase"] == "done" && s.Vars["recovered"] == true }).AtLeast(5).In(mbt.Generated),
		"request applied once on replay": mbt.Reaches(func(s itf.State) bool { return s.Vars["replayed"] == true && s.Vars["applied"] == true }).AtLeast(5).In(mbt.Generated),
		"restart same node":              mbt.SamePick("node", "crash", "restart").AtLeast(5).In(mbt.Generated),
		"recovery":                       mbt.Sequence("crash", "restart", "deliver").AtLeast(5).In(mbt.Generated),
		"loss and retry":                 mbt.Sequence("drop", "retry").AtLeast(5).In(mbt.Generated),
		"after partition":                mbt.Sequence("partition", "heal", "deliver").AtLeast(5).In(mbt.Generated),
		"duplication":                    mbt.Sequence("duplicate", "deliver").AtLeast(5).In(mbt.Generated),
		"saved retry delivered":          mbt.Observation("replayed").AtLeast(1).In(mbt.Saved),
	}
	report := mbt.Run(t, cfg)
	t.Logf("coverage: %+v", report.Coverage)
}

// This test also runs without Quint. A mismatch in the middle of the trace
// exercises Close with nodes still parked on their inboxes.
func TestOutboxRegression(t *testing.T) {
	for _, tc := range []struct {
		name     string
		defect   Defect
		mismatch string
	}{
		{"clean", Clean, ""},
		{"forgot retry", LostRetry, "retry"},
		{"completion before ACK", PrematureCompletion, "submit"},
		{"ACK before fsync", MissingSync, "deliver"},
		{"duplicate application", DoubleApply, "deliver"},
		// With only three units in play, the overflow mutant is invisible.
		{"overflow", OverflowKernel, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			result, err := mbt.ReplayFile(t, "verify/regressions/recovery.itf.json", config(tc.defect))
			if err != nil {
				t.Fatal(err)
			}
			if result.DriverErr != nil {
				t.Fatal(result.DriverErr)
			}
			if tc.mismatch == "" {
				if !result.OK() {
					t.Fatal(result.Mismatch)
				}
			} else if result.Mismatch == nil || result.Mismatch.Action != tc.mismatch {
				t.Fatalf("expected mismatch on %s, got %v", tc.mismatch, result.Mismatch)
			}
		})
	}
}

// ReplayTrace needs a testing.T to create a fresh bubble for each sample.
// Measure the complete replay (including setup, comparison and teardown),
// excluding ITF parsing and Quint startup. Wall time is diagnostic only.
func TestOutboxReplayTiming(t *testing.T) {
	const path = "verify/regressions/recovery.itf.json"
	tr, err := itf.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	const samples = 32
	cfg := config(Clean)
	var total time.Duration
	for i := range samples {
		result := mbt.ReplayTrace(t, "recovery", path, i, tr, cfg)
		if !result.OK() {
			t.Fatalf("replay failed: %+v", result)
		}
		total += result.Duration
	}
	t.Logf("mean over %d replays of %d steps: %s", samples, len(tr.States)-1, total/samples)
}
