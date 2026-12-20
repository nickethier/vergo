package turnpilot

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"net"
	"os"
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
	"github.com/nickethier/vergo/pkg/simclock"
	"github.com/nickethier/vergo/pkg/simnet"
)

type client struct {
	*socket
	id                        int
	request                   []byte
	attempts                  int
	success, failed, replyWon bool
	err                       error
	done                      chan struct{}
}

// Reset has no scheduled deadlines. Never start a blocking read unless
// the only pending response is addressed to this socket.
func challengeReady(q []simnet.Envelope[[]byte], id int, to string) bool {
	return len(q) == 1 && q[0].ID == id && q[0].From == udp(serverPort).String() && q[0].To == to
}

func TestChallengeRoute(t *testing.T) {
	q := []simnet.Envelope[[]byte]{{ID: 2, From: udp(serverPort).String(), To: udp(5002).String()}}
	if challengeReady(q, 2, udp(5001).String()) || !challengeReady(q, 2, udp(5002).String()) {
		t.Fatal("misrouted challenge")
	}
}

// Consume one challenge per client before the model begins. Nonces are
// server-generated and opaque. Only the resulting packet IDs are modeled.
func (s *service) prepare(id int) (*client, error) {
	c, err := s.listen(5000 + id)
	if err != nil {
		return nil, err
	}
	b, err := challenge(id)
	if err != nil {
		return nil, err
	}
	next := s.wire.NextID()
	if _, err = c.WriteTo(b, udp(serverPort)); err != nil {
		return nil, err
	}
	if err = s.wire.Deliver(next); err != nil {
		return nil, err
	}
	synctest.Wait()
	if !challengeReady(s.wire.Pending(), next+1, c.addr.String()) {
		return nil, errors.New("missing or misrouted TURN challenge")
	}
	if err = s.wire.Deliver(next + 1); err != nil {
		return nil, err
	}
	buf := make([]byte, 1500)
	n, _, err := c.ReadFrom(buf)
	if err != nil {
		return nil, err
	}
	nonce, err := nonceFrom(buf[:n], id)
	if err != nil {
		return nil, err
	}
	request, err := allocate(id, nonce)
	return &client{socket: c, id: id, request: request}, err
}

// Only this goroutine owns the transaction. Each read uses the actual
// socket deadline, including the second read after a retransmission.
func (c *client) run(clock *simclock.Clock, noRetry bool) error {
	for {
		if _, err := c.WriteTo(c.request, udp(serverPort)); err != nil {
			return err
		}
		c.attempts++
		deadline := clock.Now().Add(time.Second)
		if err := c.SetReadDeadline(deadline); err != nil {
			return err
		}
		var b [1500]byte
		n, from, err := c.ReadFrom(b[:])
		if errors.Is(err, os.ErrDeadlineExceeded) {
			if c.attempts == 1 && !noRetry {
				continue
			}
			c.failed = true
			return c.SetReadDeadline(time.Time{})
		}
		if err != nil {
			return err
		}
		if reply, e := inspectPacket(b[:n], c.id); e != nil || !reply || from.String() != udp(serverPort).String() {
			return fmt.Errorf("unexpected reply from %v: %v", from, e)
		}
		c.replyWon = !clock.Now().Before(deadline)
		c.success = true
		return c.SetReadDeadline(time.Time{})
	}
}

type driver struct {
	mbt.Dispatcher
	service
	clients                     [2]*client
	timeoutWon, noRetry, closed bool
	timers                      []simclock.ID
	peakReads, peakTimers       int
}

func (d *driver) Reset(context.Context) error {
	d.wire = simnet.NewNetwork()
	d.clock = simclock.New(time.Now())
	if err := d.open(); err != nil {
		return err
	}
	for i := range d.clients {
		c, err := d.prepare(i + 1)
		if err != nil {
			return err
		}
		d.clients[i] = c
	}
	type selectClient struct{ Client int }
	type packet struct {
		ID int `quint:"id"`
	}
	d.Dispatcher = mbt.Actions(
		mbt.Bind("start", func(_ context.Context, p selectClient) error {
			if p.Client < 1 || p.Client > 2 {
				return fmt.Errorf("invalid client %d", p.Client)
			}
			c := d.clients[p.Client-1]
			if c.done != nil {
				return errors.New("already started")
			}
			c.done = make(chan struct{})
			go func() { defer close(c.done); c.err = c.run(d.clock, d.noRetry) }()
			return nil
		}),
		mbt.Bind("deliver", func(_ context.Context, p packet) error { return d.wire.Deliver(p.ID) }),
		mbt.Bind("drop", func(_ context.Context, p packet) error { return d.wire.Drop(p.ID) }),
		mbt.Bind("tick", func(context.Context, struct{}) error { return d.clock.Advance(time.Second) }),
		mbt.Bind("timeout", func(_ context.Context, p selectClient) error {
			if p.Client < 1 || p.Client > 2 {
				return fmt.Errorf("invalid client %d", p.Client)
			}
			addr := d.clients[p.Client-1].addr.String()
			id, _, err := d.wire.Deadlines(addr)
			if err != nil {
				return err
			}
			for _, pkt := range d.wire.Pending() {
				if pkt.To == addr {
					d.timeoutWon = true
				}
			}
			return d.clock.Fire(id)
		}),
		mbt.Bind("stutter", func(context.Context, struct{}) error { return nil }),
	)
	return nil
}

type snapshot struct {
	Packets, Success, Failed, Allocated itf.Set
	Now, NextID                         int
	Attempts, Deadlines                 []int
	ReplyWon, TimeoutWon                bool
}

// MBT waits for quiescence before each snapshot. Observe the allocation
// callbacks and the live server count independently of client responses.
func (d *driver) Snapshot(context.Context) (snapshot, error) {
	s := snapshot{NextID: d.wire.NextID(), Now: int(d.clock.Elapsed() / time.Second), TimeoutWon: d.timeoutWon}
	if len(d.ports) != d.server.AllocationCount() || len(d.relays) != len(d.ports) || !d.listener.reading.Load() {
		return s, errors.New("server allocation or listener mismatch")
	}
	reads, timers := 1, 0
	for _, r := range d.relays {
		if !r.reading.Load() {
			return s, errors.New("inactive relay")
		}
		reads++
	}
	for _, c := range d.clients {
		if c.err != nil {
			return s, c.err
		}
		if c.success {
			s.Success.Elements = append(s.Success.Elements, c.id)
		}
		if c.failed {
			s.Failed.Elements = append(s.Failed.Elements, c.id)
		}
		if d.ports[c.id] != 0 {
			s.Allocated.Elements = append(s.Allocated.Elements, c.id)
		}
		s.ReplyWon = s.ReplyWon || c.replyWon
		s.Attempts = append(s.Attempts, c.attempts)
		id, _, err := d.wire.Deadlines(c.addr.String())
		if err != nil {
			return s, err
		}
		due, armed := d.clock.Deadline(id)
		if armed != c.reading.Load() {
			return s, errors.New("client read and timer disagree")
		}
		if armed {
			reads++
			timers++
			d.timers = append(d.timers, id)
		}
		s.Deadlines = append(s.Deadlines, int(due/time.Second))
	}
	d.peakReads = max(d.peakReads, reads)
	d.peakTimers = max(d.peakTimers, timers)
	for _, p := range d.wire.Pending() {
		id := 0
		for _, c := range d.clients {
			if p.From == c.addr.String() || p.To == c.addr.String() {
				id = c.id
			}
		}
		if id == 0 {
			return s, errors.New("missing client endpoint")
		}
		reply, err := inspectPacket(p.Body, id)
		if err != nil {
			return s, err
		}
		server := udp(serverPort).String()
		if reply {
			port, err := relayPort(p.Body)
			if err != nil || p.From != server || port != d.ports[id] {
				return s, errors.New("reply does not match allocation")
			}
		} else if !bytes.Equal(p.Body, d.clients[id-1].request) {
			return s, errors.New("transaction bytes changed")
		} else if p.To != server {
			return s, errors.New("request sent to wrong server")
		}
		s.Packets.Elements = append(s.Packets.Elements, map[string]any{"id": p.ID, "client": id, "reply": reply})
	}
	return s, nil
}

func (d *driver) Close() error {
	synctest.Wait()
	err := d.shutdown()
	for _, c := range d.clients {
		if c == nil {
			continue
		}
		err = errors.Join(err, c.Close())
		if c.done != nil {
			<-c.done
			if !errors.Is(c.err, net.ErrClosed) {
				err = errors.Join(err, c.err)
			}
		}
		if c.reading.Load() {
			err = errors.Join(err, errors.New("read survived close"))
		}
	}
	for _, id := range d.timers {
		if _, ok := d.clock.Deadline(id); ok {
			err = errors.Join(err, errors.New("timer survived close"))
		}
	}
	err = errors.Join(err, d.wire.Close(), d.clock.Close())
	d.closed = err == nil && len(d.wire.Pending()) == 0
	return err
}
