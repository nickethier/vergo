package fenced

import (
	"context"
	"errors"
	"fmt"
	"slices"
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
	"github.com/nickethier/vergo/pkg/simclock"
	"github.com/nickethier/vergo/pkg/simnet"
)

// Lose only the sync that advances the fence to 2. On restart Protect
// gets the ordinary store again, with the first write still durable.
type loseSecondSync struct{ *simnet.Store[Resource] }

func (s loseSecondSync) Sync() {
	if s.Read().High != 2 {
		s.Store.Sync()
	}
}

type recoveryState struct {
	Pending         itf.Set
	NextID          int
	Down, Restarted bool
	Decisions       []bool
	High            uint64
}

type recoveryDriver struct {
	mbt.Dispatcher
	loseSync  bool
	clock     *simclock.Clock
	wire      *simnet.Network
	resource  node
	store     simnet.Store[Resource]
	recovered Resource
	restarted bool
	decisions []bool
	high      uint64
}

func (d *recoveryDriver) start(store Store[Resource]) error {
	c, err := d.wire.ListenPacket("resource", d.clock)
	if err != nil {
		return err
	}
	d.resource.start(c, func() error { return Protect(c, store) })
	return nil
}

func (d *recoveryDriver) Reset(context.Context) error {
	d.clock = simclock.New(time.Unix(0, 0))
	d.wire = simnet.NewNetwork()
	// Start at the resource boundary with two previously issued tokens.
	clients := make(map[string]*Client)
	for i, name := range []string{"a", "b"} {
		c, err := d.wire.ListenPacket(name, d.clock)
		if err != nil {
			return err
		}
		client := &Client{Conn: c, Resource: simnet.Addr("resource")}
		client.token.Store(uint64(i + 1))
		clients[name] = client
	}
	type packet struct {
		ID int `quint:"id"`
	}
	d.Dispatcher = mbt.Actions(
		mbt.Bind("write", func(_ context.Context, p struct{ Who string }) error {
			client := clients[p.Who]
			if client == nil {
				return fmt.Errorf("unknown client %q", p.Who)
			}
			return client.Write()
		}),
		mbt.Bind("duplicate", func(_ context.Context, p packet) error {
			_, err := d.wire.Duplicate(p.ID)
			return err
		}),
		mbt.Bind("deliver", func(_ context.Context, p packet) error {
			before := d.store.Read()
			if err := d.wire.Deliver(p.ID); err != nil {
				return err
			}
			synctest.Wait()
			after := d.store.Read()
			// Observe completed operations. A rollback is exposed by
			// the next decision after restart.
			if after.Writes+after.Rejected != before.Writes+before.Rejected+1 {
				return errors.New("expected one resource decision")
			}
			d.decisions = append(d.decisions, after.Writes > before.Writes)
			d.high = after.High
			return nil
		}),
		mbt.Bind("crashResource", func(context.Context, struct{}) error {
			if d.resource.conn == nil {
				return errors.New("resource already stopped")
			}
			if err := d.resource.stop(); err != nil {
				return err
			}
			d.store.Crash()
			d.recovered = d.store.Read()
			return nil
		}),
		mbt.Bind("restartResource", func(context.Context, struct{}) error {
			if err := d.start(&d.store); err != nil {
				return err
			}
			d.restarted = true
			return nil
		}),
	)
	if d.loseSync {
		return d.start(loseSecondSync{&d.store})
	}
	return d.start(&d.store)
}

func (d *recoveryDriver) Snapshot(context.Context) (recoveryState, error) {
	s := recoveryState{
		NextID: d.wire.NextID(), Down: d.resource.conn == nil, Restarted: d.restarted,
		Decisions: slices.Clone(d.decisions), High: d.high,
	}
	for _, p := range d.wire.Pending() {
		op, token, ok := decode(p.Body)
		if !ok || op != write || p.To != "resource" {
			return recoveryState{}, fmt.Errorf("invalid write packet %d", p.ID)
		}
		s.Pending.Elements = append(s.Pending.Elements, map[string]any{"id": p.ID, "token": token})
	}
	return s, nil
}

func (d *recoveryDriver) Close() error {
	defer d.clock.Close()
	return errors.Join(d.resource.stop(), d.wire.Close())
}

func recoveryCampaign() mbt.Config[recoveryState] {
	rejection := mbt.Transition(func(before, after itf.State) bool {
		decisions, err := itf.Decode[[]bool](after.Vars["decisions"])
		return err == nil && after.Action == "deliver" && before.Vars["restarted"] == true &&
			count(before, "high") == 2 && count(after, "high") == 2 &&
			slices.Equal(decisions, []bool{true, true, false})
	}).AtLeast(1)
	return mbt.Config[recoveryState]{
		Spec: "verify/recovery.qnt", Module: "recovery", Invariant: "safe",
		Traces: 1, MaxSteps: 8, Seed: "42", RegressionsDir: "verify/recovery",
		NewDriver: func() mbt.Driver[recoveryState] { return &recoveryDriver{} },
		Require: map[string]mbt.CoverageGate{
			"stale after restart":       rejection.In(mbt.Generated),
			"saved stale after restart": rejection.In(mbt.Saved),
		},
	}
}

func TestResourceRecoveryMBT(t *testing.T) { mbt.Run(t, recoveryCampaign()) }

func TestResourceRegression(t *testing.T) {
	for _, lose := range []bool{false, true} {
		d := &recoveryDriver{loseSync: lose}
		cfg := recoveryCampaign()
		cfg.NewDriver = func() mbt.Driver[recoveryState] { return d }
		r, err := mbt.ReplayFile(t, "verify/recovery/lost-sync.itf.json", cfg)
		if err != nil || r.DriverErr != nil || r.Steps != 8 {
			t.Fatalf("lost sync=%t: unexpected replay %+v %v", lose, r, err)
		}
		if !lose {
			if !r.OK() || d.recovered != (Resource{High: 2, Writes: 2}) {
				t.Fatalf("clean recovery %+v: %v", d.recovered, r.Mismatch)
			}
			continue
		}
		if d.recovered != (Resource{High: 1, Writes: 1}) || r.Mismatch == nil ||
			r.Mismatch.Action != "deliver" || !slices.ContainsFunc(r.Mismatch.Diffs, func(diff itf.FieldDiff) bool {
			return diff.Path == "decisions[2]" && diff.Want == "false" && diff.Got == "true"
		}) {
			t.Fatalf("expected stale acceptance after recovering fence 1, got %+v: %v", d.recovered, r.Mismatch)
		}
	}
}
