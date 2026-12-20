package dnspilot

import (
	"context"
	"errors"
	"fmt"
	"net"
	"time"

	"github.com/miekg/dns"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/simclock"
	"github.com/nickethier/vergo/pkg/simnet"
)

type snapshot struct {
	Packets                 itf.Set
	NextID, Failed, Refused int
}

type driver struct {
	omitRoute       bool
	wire            *simnet.Network
	clock           *simclock.Clock
	client          net.PacketConn
	server          *dns.Server
	done            chan error
	failed, refused int
	closed          bool
}

func (d *driver) Reset(context.Context) error {
	// The server sets absolute deadlines from time.Now and interrupts
	// reads on shutdown with a deadline in the past. Use the bubble epoch.
	d.clock = simclock.New(time.Now())
	d.wire = simnet.NewNetwork()
	var err error
	d.client, err = d.wire.ListenPacket("client", d.clock)
	if err != nil {
		return err
	}
	conn, err := d.wire.ListenPacket("server", d.clock)
	if err != nil {
		return err
	}
	mux := dns.NewServeMux()
	if !d.omitRoute {
		mux.HandleFunc("fail.test.", dns.HandleFailed)
	}
	started := make(chan struct{})
	d.server = &dns.Server{PacketConn: conn, Handler: mux, NotifyStartedFunc: func() { close(started) }}
	d.done = make(chan error, 1)
	go func() { d.done <- d.server.ActivateAndServe() }()
	select {
	case <-started:
		return nil
	case err := <-d.done:
		d.done = nil
		return fmt.Errorf("DNS server exited before startup: %v", err)
	}
}

func (d *driver) Step(_ context.Context, action string, picks itf.Picks) error {
	if action == "query" {
		args, err := itf.DecodePicks[struct{ Tx int }](picks)
		if err != nil {
			return err
		}
		data, err := queryBytes(args.Tx)
		if err != nil {
			return err
		}
		_, err = d.client.WriteTo(data, simnet.Addr("server"))
		return err
	}
	args, err := itf.DecodePicks[struct {
		ID int `quint:"id"`
	}](picks)
	if err != nil {
		return err
	}
	id := args.ID
	switch action {
	case "duplicate":
		_, err := d.wire.Duplicate(id)
		return err
	case "drop":
		return d.wire.Drop(id)
	case "deliver":
		for _, p := range d.wire.Pending() {
			if p.ID != id {
				continue
			}
			if err := d.wire.Deliver(id); err != nil {
				return err
			}
			// mbt waits for the server handler before the next snapshot.
			if p.To == "server" {
				return nil
			}
			var buf [512]byte
			n, from, err := d.client.ReadFrom(buf[:])
			if err != nil {
				return err
			}
			if from != simnet.Addr("server") {
				return fmt.Errorf("unexpected sender %v", from)
			}
			_, code, err := decodePacket(buf[:n])
			if err != nil {
				return err
			}
			switch code {
			case 2:
				d.failed++
			case 5:
				d.refused++
			default:
				return fmt.Errorf("unexpected reply code %d", code)
			}
			return nil
		}
		return fmt.Errorf("no pending packet %d", id)
	default:
		return fmt.Errorf("unknown action %q", action)
	}
}

func (d *driver) Snapshot(context.Context) (snapshot, error) {
	s := snapshot{NextID: d.wire.NextID(), Failed: d.failed, Refused: d.refused}
	for _, p := range d.wire.Pending() {
		tx, code, err := decodePacket(p.Body)
		if err != nil {
			return s, fmt.Errorf("packet %d: %w", p.ID, err)
		}
		from, to := "client", "server"
		if code != 0 {
			from, to = to, from
		}
		if p.From != from || p.To != to {
			return s, fmt.Errorf("wrong direction for packet %d", p.ID)
		}
		s.Packets.Elements = append(s.Packets.Elements, map[string]any{"id": p.ID, "tx": tx, "rcode": code})
	}
	return s, nil
}

func (d *driver) Close() error {
	var err error
	if d.done != nil {
		// Shutdown interrupts the listener and waits for its request workers.
		read, _, lookup := d.wire.Deadlines("server")
		if _, armed := d.clock.Deadline(read); lookup != nil || !armed {
			err = errors.Join(lookup, errors.New("expected active server read deadline"))
		}
		err = errors.Join(err, d.server.Shutdown(), <-d.done)
		if _, _, e := d.wire.Deadlines("server"); !errors.Is(e, net.ErrClosed) {
			err = errors.Join(err, errors.New("server socket still bound"))
		}
		if _, armed := d.clock.Deadline(read); armed {
			err = errors.Join(err, errors.New("read deadline still armed"))
		}
	}
	if d.wire != nil {
		err = errors.Join(err, d.wire.Close())
	}
	if d.clock != nil {
		err = errors.Join(err, d.clock.Close())
	}
	d.closed = true
	return err
}
