package probe

import (
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"net"
	"testing"
	"time"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
	"github.com/nickethier/vergo/pkg/simclock"
	"github.com/nickethier/vergo/pkg/simnet"
)

type endpoint struct {
	clock  *simclock.Clock
	socket net.PacketConn
	done   chan error
}

func (e *endpoint) start(n *simnet.Network, name string, run func(net.PacketConn, func() time.Time) error) error {
	e.clock = simclock.New(time.Unix(0, 0))
	var err error
	e.socket, err = n.ListenPacket(name, e.clock)
	if err != nil {
		return err
	}
	e.done = make(chan error, 1)
	go func() { e.done <- run(e.socket, e.clock.Now) }()
	return nil
}

func (e *endpoint) stop() error {
	if e.clock == nil {
		return nil
	}
	defer e.clock.Close()
	if e.socket == nil {
		return nil
	}
	err := e.socket.Close()
	if exit := <-e.done; !errors.Is(exit, net.ErrClosed) {
		err = errors.Join(err, fmt.Errorf("unexpected service exit: %v", exit))
	}
	e.socket = nil
	return err
}

type driver struct {
	mbt.Dispatcher
	net            *simnet.Network
	sender, server endpoint
	client         Client
	acceptStale    bool
}

// Negative control: the receiver attributes an old reply to the current request.
type miscorrelated struct {
	net.PacketConn
	client *Client
}

func (c miscorrelated) ReadFrom(p []byte) (int, net.Addr, error) {
	n, from, err := c.PacketConn.ReadFrom(p)
	if err == nil && n == 12 {
		binary.BigEndian.PutUint32(p, c.client.Sequence)
	}
	return n, from, err
}

func (d *driver) Reset(context.Context) error {
	d.net = simnet.NewNetwork()
	d.Dispatcher = d.actions()
	if err := d.server.start(d.net, "server", Serve); err != nil {
		return err
	}
	return d.sender.start(d.net, "client", func(c net.PacketConn, now func() time.Time) error {
		if d.acceptStale {
			c = miscorrelated{c, &d.client}
		}
		return d.client.Run(c, simnet.Addr("server"), now, 2*time.Second)
	})
}

func (d *driver) Close() error {
	return errors.Join(d.sender.stop(), d.server.stop(), d.net.Close())
}

func (d *driver) actions() mbt.Dispatcher {
	type packet struct {
		ID int `quint:"id"`
	}
	type jump struct{ Delta int }
	return mbt.Actions(
		mbt.Bind("tick", func(context.Context, struct{}) error {
			if err := d.sender.clock.Advance(2 * time.Second); err != nil {
				return err
			}
			if d.server.socket != nil {
				return d.server.clock.Advance(time.Second)
			}
			return nil
		}),
		mbt.Bind("toggle", func(context.Context, struct{}) error {
			c := d.sender.clock
			if c.Paused() {
				c.Resume()
			} else {
				c.Pause()
			}
			return nil
		}),
		mbt.Bind("jump", func(_ context.Context, j jump) error {
			return d.server.clock.Adjust(time.Duration(j.Delta) * time.Second)
		}),
		mbt.Bind("fire", func(context.Context, struct{}) error {
			id, _, err := d.net.Deadlines("client")
			if err != nil {
				return err
			}
			return d.sender.clock.Fire(id)
		}),
		mbt.Bind("crash", func(context.Context, struct{}) error { return d.server.stop() }),
		mbt.Bind("restart", func(context.Context, struct{}) error {
			if d.server.socket != nil {
				return errors.New("server already up")
			}
			return d.server.start(d.net, "server", Serve)
		}),
		mbt.Bind("partition", func(context.Context, struct{}) error { d.net.Partition("client", "server"); return nil }),
		mbt.Bind("heal", func(context.Context, struct{}) error { d.net.Heal("client", "server"); return nil }),
		mbt.Bind("deliver", func(_ context.Context, p packet) error { return d.net.Deliver(p.ID) }),
		mbt.Bind("duplicate", func(_ context.Context, p packet) error { _, err := d.net.Duplicate(p.ID); return err }),
		mbt.Bind("drop", func(_ context.Context, p packet) error { return d.net.Drop(p.ID) }),
	)
}

type state struct {
	Packets                       itf.Set
	NextID                        int
	Seq                           uint32
	Replies, Timeouts, Ignored    int
	LastStamp, Wall, Elapsed, Due int64
	Paused, Up, Split             bool
}

// Inspect the actual armed deadline and decode the bytes in flight. No
// expected model state is passed to the driver. MBT waits before Snapshot.
func (d *driver) Snapshot(context.Context) (state, error) {
	id, _, err := d.net.Deadlines("client")
	if err != nil {
		return state{}, err
	}
	due, ok := d.sender.clock.Deadline(id)
	if !ok {
		return state{}, errors.New("client has no active deadline")
	}
	if due%time.Second != 0 || d.sender.clock.Elapsed()%time.Second != 0 || d.server.clock.Now().Nanosecond() != 0 {
		return state{}, errors.New("clock or deadline is off the model's one-second grid")
	}
	s := state{
		NextID: d.net.NextID(), Seq: d.client.Sequence, Replies: d.client.Replies, Timeouts: d.client.Timeouts,
		Ignored: d.client.Ignored, LastStamp: d.client.LastStamp, Wall: d.server.clock.Now().Unix(),
		Elapsed: int64(d.sender.clock.Elapsed() / time.Second), Due: int64(due / time.Second),
		Paused: d.sender.clock.Paused(), Up: d.server.socket != nil, Split: d.net.Partitioned("client", "server"),
	}
	for _, p := range d.net.Pending() {
		var stamp int64
		switch {
		case p.From == "server" && p.To == "client" && len(p.Body) == 12:
			stamp = int64(binary.BigEndian.Uint64(p.Body[4:]))
		case p.From == "client" && p.To == "server" && len(p.Body) == 4:
		default:
			return state{}, fmt.Errorf("unexpected datagram %+v", p)
		}
		body := map[string]any{"seq": binary.BigEndian.Uint32(p.Body), "reply": p.From == "server", "stamp": stamp}
		s.Packets.Elements = append(s.Packets.Elements, map[string]any{"id": p.ID, "body": body})
	}
	return s, nil
}

func number(s itf.State, key string) int {
	n, err := itf.Decode[int](s.Vars[key])
	// Invalid coverage inputs must fail the campaign.
	if err != nil {
		panic(err)
	}
	return n
}

func tieWonBy(action string) mbt.Predicate {
	return mbt.Transition(func(before, after itf.State) bool {
		if after.Action != action || before.Vars["split"] != false || number(before, "elapsed") != number(before, "due") || len(before.Vars["packets"].(itf.Set).Elements) >= 4 {
			return false
		}
		if action == "deliver" {
			return number(after, "replies") > number(before, "replies")
		}
		for _, packet := range before.Vars["packets"].(itf.Set).Elements {
			body := packet.(map[string]any)["body"].(map[string]any)
			seq, err := itf.Decode[int](body["seq"])
			if err != nil {
				panic(err)
			}
			if body["reply"] == true && seq == number(before, "seq") {
				return true
			}
		}
		return false
	})
}

// Only delivering a request creates a packet without accepting a reply.
func respondedAfterRestart(tr *itf.Trace) bool {
	restarted := false
	for i, after := range tr.States {
		if after.Action == "restart" {
			restarted = true
		}
		if i > 0 && restarted && after.Action == "deliver" {
			before := tr.States[i-1]
			if number(before, "nextID") < number(after, "nextID") && number(before, "replies") == number(after, "replies") {
				return true
			}
		}
	}
	return false
}

func campaign() mbt.Config[state] {
	return mbt.Config[state]{
		Spec: "verify/probe.qnt", Module: "probe", Invariant: "safe",
		Traces: 80, MaxSteps: 36, Seed: "42", RegressionsDir: "verify/regressions",
		NewDriver: func() mbt.Driver[state] { return &driver{} },
		Require: map[string]mbt.CoverageGate{
			"delivery wins tie":   tieWonBy("deliver").AtLeast(2).In(mbt.Generated),
			"expiry wins tie":     tieWonBy("fire").AtLeast(2).In(mbt.Generated),
			"ignored stale reply": mbt.Reaches(func(s itf.State) bool { return number(s, "ignored") > 0 }).AtLeast(2).In(mbt.Generated),
			"wall jump":           mbt.Action("jump").AtLeast(5).In(mbt.Generated),
			"duplicate":           mbt.Action("duplicate").AtLeast(5).In(mbt.Generated),
			"loss":                mbt.Action("drop").AtLeast(5).In(mbt.Generated),
			"timeout":             mbt.Sequence("tick", "fire").AtLeast(8).In(mbt.Generated),
			"recovery":            mbt.Predicate(respondedAfterRestart).AtLeast(3).In(mbt.Generated),
			"paused tick":         mbt.Transition(func(before, after itf.State) bool { return before.Vars["paused"] == true && after.Action == "tick" }).AtLeast(3).In(mbt.Generated),
			"post-heal delivery":  mbt.Sequence("partition", "heal", "deliver").AtLeast(3).In(mbt.Generated),
			"late reply":          mbt.Reaches(func(s itf.State) bool { return number(s, "ignored") > 0 }).AtLeast(1).In(mbt.Saved),
		},
	}
}

func TestProbeMBT(t *testing.T) { mbt.Run(t, campaign()) }

func TestProbeRegression(t *testing.T) {
	cfg := campaign()
	const path = "verify/regressions/late.itf.json"
	for _, bad := range []bool{false, true} {
		cfg.NewDriver = func() mbt.Driver[state] { return &driver{acceptStale: bad} }
		r, err := mbt.ReplayFile(t, path, cfg)
		if err != nil || r.DriverErr != nil {
			t.Fatal(err, r.DriverErr)
		}
		if !bad && !r.OK() {
			t.Fatal(r.Mismatch)
		}
		if bad && (r.Mismatch == nil || r.Mismatch.Action != "deliver" || r.Steps != 8) {
			t.Fatalf("expected mid-trace divergence, got %+v", r)
		}
	}
}
