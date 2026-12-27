package simnet

import (
	"bytes"
	"net"
	"os"
	"sync"
	"time"

	"github.com/nickethier/vergo/pkg/simclock"
)

// Addr is the name of a node or socket, scoped to its Network or Streams.
type Addr string

func (a Addr) Network() string { return "simnet" }
func (a Addr) String() string  { return string(a) }

// Network adapts a Router to net.PacketConn. A driver controls delivery and
// fires eligible deadline timers on each node's clock. The zero value works.
// Do not copy a Network after first use.
type Network struct {
	// Serialize packet assignment, expiry and close. Each blocked reader
	// receives exactly one committed result regardless of when it resumes.
	mu        sync.Mutex
	wire      Router[[]byte]
	listeners map[string]*packetConn
	closed    bool
}

// NewNetwork creates an empty, connected datagram network.
func NewNetwork() *Network { return &Network{} }

// ListenPacket binds a name to a new socket incarnation. Deadlines use
// clock's local time. The caller owns the clock and may share it among
// sockets on the same node. Closing the clock retires those sockets.
func (n *Network) ListenPacket(name string, clock *simclock.Clock) (net.PacketConn, error) {
	n.mu.Lock()
	defer n.mu.Unlock()
	if n.closed {
		return nil, net.ErrClosed
	}
	if name == "" {
		return nil, &net.AddrError{Err: "empty simnet address", Addr: name}
	}
	if clock == nil {
		return nil, &net.AddrError{Err: "missing simclock", Addr: name}
	}
	select {
	case <-clock.Done():
		return nil, net.ErrClosed
	default:
	}
	if n.bound(name) {
		return nil, &net.AddrError{Err: "simnet address in use", Addr: name}
	}
	c := &packetConn{network: n, clock: clock, addr: Addr(name)}
	if n.listeners == nil {
		n.listeners = make(map[string]*packetConn)
	}
	n.listeners[name] = c
	return c, nil
}

// bound requires n.mu and retires stale listeners before a rebind.
func (n *Network) bound(name string) bool {
	c := n.listeners[name]
	return c != nil && c.active()
}

// Deliver commits a packet to the oldest waiting reader or queues it in
// arrival order. An unreachable or unbound destination leaves it in flight.
func (n *Network) Deliver(id int) error {
	n.mu.Lock()
	defer n.mu.Unlock()
	if n.closed {
		return net.ErrClosed
	}
	e, err := n.wire.deliver(id, n.bound)
	if err != nil {
		return err
	}
	c := n.listeners[e.To]
	if len(c.readers) > 0 {
		c.readers[0] <- received{packet: e}
		c.readers[0] = nil
		c.readers = c.readers[1:]
	} else {
		c.inbox = append(c.inbox, e)
	}
	return nil
}

// Pending snapshots all in-flight datagrams in transmission order.
// Each payload is an independent copy.
func (n *Network) Pending() []Envelope[[]byte] {
	n.mu.Lock()
	defer n.mu.Unlock()
	packets := n.wire.Pending()
	for i := range packets {
		packets[i].Body = bytes.Clone(packets[i].Body)
	}
	return packets
}

// NextID reports the next transmission ID.
func (n *Network) NextID() int {
	n.mu.Lock()
	defer n.mu.Unlock()
	return n.wire.NextID()
}

// Duplicate queues another copy with a fresh transmission ID.
func (n *Network) Duplicate(id int) (int, error) {
	n.mu.Lock()
	defer n.mu.Unlock()
	if n.closed {
		return 0, net.ErrClosed
	}
	return n.wire.Duplicate(id)
}

// Drop discards an in-flight packet, including across a partition.
func (n *Network) Drop(id int) error {
	n.mu.Lock()
	defer n.mu.Unlock()
	if n.closed {
		return net.ErrClosed
	}
	return n.wire.Drop(id)
}

// Partition blocks delivery in both directions, including queued traffic.
func (n *Network) Partition(a, b string) {
	n.mu.Lock()
	defer n.mu.Unlock()
	if !n.closed {
		n.wire.Partition(a, b)
	}
}

// Heal restores delivery across the given link.
func (n *Network) Heal(a, b string) {
	n.mu.Lock()
	defer n.mu.Unlock()
	n.wire.Heal(a, b)
}

// Partitioned reports whether a link is blocked.
func (n *Network) Partitioned(a, b string) bool {
	n.mu.Lock()
	defer n.mu.Unlock()
	return n.wire.Partitioned(a, b)
}

// Deadlines reports pending read and write timer IDs for a listener. A zero
// ID denotes an unset or already expired deadline. SetDeadline arms one
// shared timer, so the IDs can be equal.
func (n *Network) Deadlines(name string) (read, write simclock.ID, err error) {
	n.mu.Lock()
	defer n.mu.Unlock()
	if !n.bound(name) {
		return read, write, net.ErrClosed
	}
	c := n.listeners[name]
	if c.read != nil && !c.read.expired {
		read = c.read.timer.ID()
	}
	if c.write != nil && !c.write.expired {
		write = c.write.timer.ID()
	}
	return read, write, nil
}

// Close retires all listeners, stops their deadline timers and discards
// pending traffic. The network cannot be reused after Close.
func (n *Network) Close() error {
	n.mu.Lock()
	defer n.mu.Unlock()
	if n.closed {
		return net.ErrClosed
	}
	n.closed = true
	for _, c := range n.listeners {
		c.closeLocked()
	}
	n.wire = Router[[]byte]{}
	return nil
}

type packetConn struct {
	network *Network
	addr    Addr
	clock   *simclock.Clock
	// All mutable fields are protected by network.mu.
	closed      bool
	inbox       []Envelope[[]byte]
	readers     []chan received
	read, write *deadline
}

type received struct {
	packet Envelope[[]byte]
	err    error
}

type deadline struct {
	timer   *simclock.Timer
	expired bool
}

func (c *packetConn) LocalAddr() net.Addr { return c.addr }

func (c *packetConn) active() bool {
	if !c.closed {
		select {
		case <-c.clock.Done():
			c.closeLocked()
		default:
		}
	}
	return !c.closed
}

func (c *packetConn) opError(op string, err error) error {
	return &net.OpError{Op: op, Net: c.addr.Network(), Source: c.addr, Err: err}
}

func (c *packetConn) WriteTo(data []byte, to net.Addr) (int, error) {
	n := c.network
	n.mu.Lock()
	defer n.mu.Unlock()
	if !c.active() {
		return 0, c.opError("write", net.ErrClosed)
	}
	if c.write != nil && c.write.expired {
		return 0, c.opError("write", os.ErrDeadlineExceeded)
	}
	var addr Addr
	switch a := to.(type) {
	case Addr:
		addr = a
	case *Addr:
		if a != nil {
			addr = *a
		}
	}
	if addr == "" {
		return 0, c.opError("write", &net.AddrError{Err: "expected nonempty simnet.Addr"})
	}
	n.wire.Send(string(c.addr), string(addr), bytes.Clone(data))
	return len(data), nil
}

func (c *packetConn) ReadFrom(buf []byte) (int, net.Addr, error) {
	n := c.network
	n.mu.Lock()
	switch {
	case !c.active():
		n.mu.Unlock()
		return 0, nil, c.opError("read", net.ErrClosed)
	case c.read != nil && c.read.expired:
		n.mu.Unlock()
		return 0, nil, c.opError("read", os.ErrDeadlineExceeded)
	case len(c.inbox) > 0:
		e := c.inbox[0]
		c.inbox[0] = Envelope[[]byte]{}
		c.inbox = c.inbox[1:]
		n.mu.Unlock()
		return copy(buf, e.Body), Addr(e.From), nil
	}
	ready := make(chan received, 1)
	c.readers = append(c.readers, ready)
	n.mu.Unlock()
	var r received
	select {
	case r = <-ready:
	case <-c.clock.Done():
		// A packet or expiry may have committed before the clock closed.
		// Close completes only unassigned readers, so both paths consume the
		// same result even if both cases are ready.
		_ = c.Close()
		r = <-ready
	}
	if r.err != nil {
		return 0, nil, c.opError("read", r.err)
	}
	return copy(buf, r.packet.Body), Addr(r.packet.From), nil
}

func (c *packetConn) failReads(err error) {
	for _, reader := range c.readers {
		reader <- received{err: err}
	}
	c.readers = nil
}

func (c *packetConn) Close() error {
	c.network.mu.Lock()
	defer c.network.mu.Unlock()
	if c.closed {
		return net.ErrClosed
	}
	c.closeLocked()
	return nil
}

func (c *packetConn) closeLocked() {
	c.closed = true
	delete(c.network.listeners, string(c.addr))
	c.inbox = nil
	c.setLocked(nil, true, true)
	c.failReads(net.ErrClosed)
}

func (c *packetConn) SetDeadline(t time.Time) error      { return c.set(t, true, true) }
func (c *packetConn) SetReadDeadline(t time.Time) error  { return c.set(t, true, false) }
func (c *packetConn) SetWriteDeadline(t time.Time) error { return c.set(t, false, true) }

func (c *packetConn) set(t time.Time, read, write bool) error {
	c.network.mu.Lock()
	defer c.network.mu.Unlock()
	if !c.active() {
		return c.opError("set", net.ErrClosed)
	}
	var d *deadline
	if !t.IsZero() {
		d = &deadline{}
		timer, err := c.clock.AtFunc(t, func() {
			c.network.mu.Lock()
			defer c.network.mu.Unlock()
			// A concurrent reset may have superseded this callback after Fire
			// committed but before the callback acquired the network lock.
			d.expired = true
			if c.read == d {
				c.failReads(os.ErrDeadlineExceeded)
			}
		})
		if err != nil {
			return c.opError("set", err)
		}
		d.timer = timer
		d.expired = timer == nil
	}
	c.setLocked(d, read, write)
	return nil
}

// Keep the original timer alive when the other direction still uses it.
func (c *packetConn) setLocked(d *deadline, read, write bool) {
	oldRead, oldWrite := c.read, c.write
	if read {
		c.read = d
	}
	if write {
		c.write = d
	}
	if oldWrite == oldRead {
		oldWrite = nil // SetDeadline arms a single timer for both directions.
	}
	for _, old := range []*deadline{oldRead, oldWrite} {
		if old != nil && old.timer != nil && old != c.read && old != c.write {
			old.timer.Stop()
		}
	}
	if read && d != nil && d.expired {
		c.failReads(os.ErrDeadlineExceeded)
	}
}
