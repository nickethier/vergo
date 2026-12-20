package fenced

import (
	"context"
	"errors"
	"fmt"
	"net"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
	"github.com/nickethier/vergo/pkg/simclock"
	"github.com/nickethier/vergo/pkg/simnet"
)

type node struct {
	conn net.PacketConn
	done chan error
}

func (n *node) start(c net.PacketConn, serve func() error) {
	n.conn = c
	n.done = make(chan error, 1)
	go func() { n.done <- serve() }()
}

func (n *node) stop() error {
	if n.conn == nil {
		return nil
	}
	err := n.conn.Close()
	if exit := <-n.done; !errors.Is(exit, net.ErrClosed) {
		err = errors.Join(err, fmt.Errorf("unexpected node exit: %v", exit))
	}
	n.conn = nil
	return err
}

// Mutate only the storage or clock seam. The service and wire code are shared.
type unsynced struct{ *simnet.Store[Lease] }

func (unsynced) Sync() {}

type forgetRenewal struct{ *simnet.Store[Lease] }

func (s forgetRenewal) Read() Lease { l := s.Store.Read(); l.Renewed = 0; return l }

type forgetFence struct{ *simnet.Store[Resource] }

func (s forgetFence) Read() Resource { r := s.Store.Read(); r.High = 0; return r }

// rejectRepeat mistakes an unchanged fence for a duplicate operation.
// Preserve the fence so the observer must check the decision itself.
type rejectRepeat struct{ *simnet.Store[Resource] }

func (s rejectRepeat) Write(next Resource) {
	prev := s.Read()
	if next.Writes > prev.Writes && next.High == prev.High {
		next.Writes = prev.Writes
		next.Rejected++
	}
	s.Store.Write(next)
}

type driver struct {
	mbt.Dispatcher
	fault                                     string
	granted, decisions                        []bool
	wire                                      *simnet.Network
	clock                                     *simclock.Clock
	issuer, resource                          node
	clients                                   [2]node
	a, b                                      Client
	lease                                     simnet.Store[Lease]
	data                                      simnet.Store[Resource]
	recovered, duplicateRenewal               bool
	expired, highest                          uint64
	protectedUntil, lastExtension             uint64
	badDecision, equalAccepted, staleRejected bool
}

func (d *driver) now() uint64 { return uint64(d.clock.Elapsed() / time.Second) }

func (d *driver) startIssuer() error {
	c, err := d.wire.ListenPacket("issuer", d.clock)
	if err != nil {
		return err
	}
	var store Store[Lease] = &d.lease
	ticks := d.now
	switch d.fault {
	case "lost-renewal":
		store = loseRenewalSync{&d.lease}
	case "unsynced":
		store = unsynced{&d.lease}
	case "clock":
		ticks = func() uint64 { return uint64(d.clock.Now().Unix()) }
	case "renewal":
		store = forgetRenewal{&d.lease}
	}
	d.issuer.start(c, func() error { return Issue(c, store, ticks) })
	return nil
}

func (d *driver) Reset(context.Context) error {
	d.clock = simclock.New(time.Unix(0, 0))
	d.wire = simnet.NewNetwork()
	d.Dispatcher = d.actions()
	if err := d.startIssuer(); err != nil {
		return err
	}
	if err := d.startResource(); err != nil {
		return err
	}
	for i, p := range []*Client{&d.a, &d.b} {
		c, err := d.wire.ListenPacket([]string{"a", "b"}[i], d.clock)
		if err != nil {
			return err
		}
		p.Conn, p.Issuer, p.Resource = c, simnet.Addr("issuer"), simnet.Addr("resource")
		d.clients[i].start(c, p.Listen)
	}
	return nil
}

func (d *driver) startResource() error {
	r, err := d.wire.ListenPacket("resource", d.clock)
	if err != nil {
		return err
	}
	var store Store[Resource] = &d.data
	switch d.fault {
	case "lost-fence":
		store = loseSecondSync{&d.data}
	case "stale":
		store = forgetFence{&d.data}
	case "equal":
		store = rejectRepeat{&d.data}
	}
	d.resource.start(r, func() error { return Protect(r, store) })
	return nil
}

func (d *driver) Close() error {
	defer d.clock.Close()
	return errors.Join(d.issuer.stop(), d.resource.stop(), d.clients[0].stop(), d.clients[1].stop(), d.wire.Close())
}

func (d *driver) crash() error {
	if d.issuer.conn == nil {
		return errors.New("issuer already down")
	}
	if err := d.issuer.stop(); err != nil {
		return err
	}
	d.lease.Crash()
	return nil
}

func (d *driver) restart() error {
	if err := d.startIssuer(); err != nil {
		return err
	}
	d.recovered = d.recovered || d.lease.Read().Epoch > 0
	return nil
}

func (d *driver) actions() mbt.Dispatcher {
	local := func(name string, f func() error) mbt.Binding {
		return mbt.Bind(name, func(context.Context, struct{}) error { return f() })
	}
	client := func(name string, f func(*Client) error) mbt.Binding {
		return mbt.Bind(name, func(_ context.Context, p struct{ Who string }) error {
			switch p.Who {
			case "a":
				return f(&d.a)
			case "b":
				return f(&d.b)
			}
			return fmt.Errorf("unknown client %q", p.Who)
		})
	}
	packet := func(name string, f func(int) error) mbt.Binding {
		return mbt.Bind(name, func(_ context.Context, p struct {
			ID int `quint:"id"`
		}) error {
			return f(p.ID)
		})
	}
	return mbt.Actions(
		client("acquire", (*Client).Acquire), client("renew", (*Client).Renew), client("write", (*Client).Write),
		local("tick", func() error { return d.clock.Advance(time.Second) }),
		local("jump", func() error { return d.clock.Adjust(3 * time.Second) }),
		local("crash", d.crash), local("restart", d.restart),
		local("partition", func() error { d.wire.Partition("a", "resource"); return nil }),
		local("heal", func() error { d.wire.Heal("a", "resource"); return nil }),
		packet("drop", d.wire.Drop),
		packet("duplicate", func(id int) error { _, err := d.wire.Duplicate(id); return err }),
		packet("deliver", d.deliver),
	)
}

// Observe the actual delivery and the resulting state after the handler returns.
func (d *driver) deliver(id int) error {
	for _, p := range d.wire.Pending() {
		if p.ID != id {
			continue
		}
		op, t, ok := decode(p.Body)
		if !ok {
			return errors.New("malformed datagram")
		}
		l, before := d.lease.Read(), d.data.Read()
		nextID := d.wire.NextID()
		if err := d.wire.Deliver(id); err != nil {
			return err
		}
		synctest.Wait()
		// Observe actual grants and write decisions, independent of the
		// issuer's clock, durable record and resource's current fence.
		const ttl = 2
		if d.lease.Read().Epoch > l.Epoch {
			d.badDecision = d.badDecision || d.now() < d.protectedUntil
			d.protectedUntil = d.now() + ttl
		} else if op == renew && l.Owner == p.From && t == l.Epoch && d.lastExtension < t && d.now() < d.protectedUntil {
			d.protectedUntil += ttl
			d.lastExtension = t
		}
		if op == renew && l.Owner == p.From && t == l.Epoch && t == l.Renewed && d.now() < l.Until {
			d.duplicateRenewal = true
		}
		if op == get {
			// An acquisition succeeds exactly when the issuer enqueues a reply.
			d.granted = append(d.granted, d.wire.NextID() > nextID)
		}
		if op == write {
			after := d.data.Read()
			accepted := after.Writes > before.Writes
			rejected := after.Rejected > before.Rejected
			if after.Writes+after.Rejected != before.Writes+before.Rejected+1 {
				return errors.New("expected one resource decision")
			}
			d.decisions = append(d.decisions, accepted)
			want := t > 0 && t >= d.highest
			d.badDecision = d.badDecision || accepted != want || accepted == rejected
			d.equalAccepted = d.equalAccepted || (accepted && t > 0 && t == d.highest)
			d.staleRejected = d.staleRejected || (rejected && t > 0 && t < d.highest)
			d.highest = max(d.highest, t)
			if accepted && (t < l.Epoch || d.now() >= l.Until) {
				d.expired++
			}
		}
		return nil
	}
	return fmt.Errorf("packet %d not in flight", id)
}

type state struct {
	ProtectedUntil, LastExtension                         uint64
	BadDecision, EqualAcceptedSeen, StaleRejectedSeen     bool
	Now, Wall, Epoch, Until, Renewed                      uint64
	A, B, High, Writes, Rejected                          uint64
	ExpiredWrites, HighWater                              uint64
	Down, Split, RecoveredGrantSeen, DuplicateRenewalSeen bool
	Owner                                                 string
	Packets                                               itf.Set
	NextID                                                int
}

func (d *driver) Snapshot(context.Context) (state, error) {
	l, r := d.lease.Read(), d.data.Read()
	s := state{Now: d.now(), Wall: uint64(d.clock.Now().Unix()), Epoch: l.Epoch, Owner: l.Owner, Until: l.Until, Renewed: l.Renewed,
		A: d.a.token.Load(), B: d.b.token.Load(), High: r.High, Writes: r.Writes, Rejected: r.Rejected,
		Down: d.issuer.conn == nil, Split: d.wire.Partitioned("a", "resource"), NextID: d.wire.NextID(),
		ProtectedUntil: d.protectedUntil, LastExtension: d.lastExtension, BadDecision: d.badDecision,
		EqualAcceptedSeen: d.equalAccepted, StaleRejectedSeen: d.staleRejected,
		RecoveredGrantSeen: d.recovered, DuplicateRenewalSeen: d.duplicateRenewal, ExpiredWrites: d.expired, HighWater: d.highest}
	for _, p := range d.wire.Pending() {
		op, t, ok := decode(p.Body)
		if !ok {
			return state{}, fmt.Errorf("invalid packet %d", p.ID)
		}
		body := map[string]any{"kind": [...]string{get: "get", grant: "grant", renew: "renew", write: "write"}[op], "token": t, "src": p.From, "to": p.To}
		s.Packets.Elements = append(s.Packets.Elements, map[string]any{"id": p.ID, "body": body})
	}
	return s, nil
}
