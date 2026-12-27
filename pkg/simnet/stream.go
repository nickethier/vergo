package simnet

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"net"
	"os"
	"sync"
	"syscall"
	"time"

	"github.com/nickethier/vergo/pkg/simclock"
)

// Streams is a network of connections, as TCP provides. Code under test uses
// it through net.Listener and net.Conn, so net/http and gRPC run on it
// unchanged. What one side writes stays on its way until the driver delivers
// it. Bytes of one direction are never lost, repeated or reordered, but a
// connection can break, and then nobody knows what the other side has read.
//
// Create Streams inside the synctest bubble. Do not copy it after first use.
type Streams struct {
	mu        sync.Mutex
	changed   *sync.Cond // A listener, a link or a dialer's context changed.
	listeners map[string]*streamListener
	streams   []*Stream
	blocked   map[[2]string]bool
	clocks    map[string]*simclock.Clock
	closed    bool
}

// NewStreams creates a network without connections.
func NewStreams() *Streams {
	s := &Streams{
		listeners: make(map[string]*streamListener),
		blocked:   make(map[[2]string]bool),
		clocks:    make(map[string]*simclock.Clock),
	}
	s.changed = sync.NewCond(&s.mu)
	return s
}

// Stream is the driver's view of one connection. ID counts from one in the
// order of the dials.
type Stream struct {
	ID       int
	From, To string // The side that dialed, and the listener.
	ToServer *Flow
	ToClient *Flow

	net  *Streams
	open bool
}

// Flow is one direction of a Stream. It keeps what was written and not yet
// delivered.
type Flow struct {
	stream *Stream
	// net.mu protects the rest.
	held      []byte
	heldEnd   bool // The writer closed after the held bytes.
	ready     []byte
	ended     bool // The reader finds the end after the ready bytes.
	readerOff bool // The reader closed its side.
	arrived   *sync.Cond
}

// Listen accepts connections to a name. It replaces net.Listen.
func (s *Streams) Listen(name string) (net.Listener, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil, net.ErrClosed
	}
	if name == "" {
		return nil, &net.AddrError{Err: "empty simnet address", Addr: name}
	}
	if s.listeners[name] != nil {
		return nil, &net.OpError{Op: "listen", Net: "simnet", Addr: Addr(name), Err: syscall.EADDRINUSE}
	}
	l := &streamListener{net: s, name: name, waiting: sync.NewCond(&s.mu)}
	s.listeners[name] = l
	s.changed.Broadcast()
	return l, nil
}

// UseClock makes later connections of a node take their read and write
// deadlines from a clock. The driver then fires them. Without it, deadlines
// follow the time of the bubble, which net/http and gRPC need.
func (s *Streams) UseClock(name string, clock *simclock.Clock) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.clocks[name] = clock
}

// Dialer returns the function that http.Transport.DialContext takes. It
// ignores the network and the port, unless a listener's name includes the port.
func (s *Streams) Dialer(from string) func(ctx context.Context, network, address string) (net.Conn, error) {
	return func(ctx context.Context, _, address string) (net.Conn, error) {
		return s.Dial(ctx, from, address)
	}
}

// Dial connects to a listener at once, without a step of the driver. It fails
// if nobody listens. Across a partition it waits until ctx ends or the link
// heals.
func (s *Streams) Dial(ctx context.Context, from, to string) (net.Conn, error) {
	stop := context.AfterFunc(ctx, func() {
		s.mu.Lock()
		defer s.mu.Unlock()
		s.changed.Broadcast()
	})
	defer stop()
	s.mu.Lock()
	defer s.mu.Unlock()
	fail := func(err error) (net.Conn, error) {
		return nil, &net.OpError{Op: "dial", Net: "simnet", Source: Addr(from), Addr: Addr(to), Err: err}
	}
	name := to
	if host, _, err := net.SplitHostPort(to); err == nil && s.listeners[to] == nil {
		name = host
	}
	for {
		if err := ctx.Err(); err != nil {
			return fail(err)
		}
		if s.closed {
			return fail(net.ErrClosed)
		}
		if !s.blocked[link(from, name)] {
			break
		}
		s.changed.Wait()
	}
	l := s.listeners[name]
	if l == nil {
		return fail(syscall.ECONNREFUSED)
	}
	st := &Stream{ID: len(s.streams) + 1, From: from, To: name, net: s, open: true}
	st.ToServer = &Flow{stream: st, arrived: sync.NewCond(&s.mu)}
	st.ToClient = &Flow{stream: st, arrived: sync.NewCond(&s.mu)}
	s.streams = append(s.streams, st)
	l.queue = append(l.queue, &streamConn{in: st.ToServer, out: st.ToClient, local: Addr(name), remote: Addr(from), clock: s.clocks[name]})
	l.waiting.Signal()
	return &streamConn{in: st.ToClient, out: st.ToServer, local: Addr(from), remote: Addr(name), clock: s.clocks[from]}, nil
}

// Streams returns every connection in the order of the dials, including those
// that have ended.
func (s *Streams) Streams() []*Stream {
	s.mu.Lock()
	defer s.mu.Unlock()
	return append([]*Stream(nil), s.streams...)
}

// Stream returns the connection with an ID.
func (s *Streams) Stream(id int) (*Stream, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if id < 1 || id > len(s.streams) {
		return nil, fmt.Errorf("simnet: no connection %d", id)
	}
	return s.streams[id-1], nil
}

// DeliverAll delivers what is on its way on every connection, except across a
// partition, and reports whether there was anything. Call it in a loop with
// synctest.Wait to get through a handshake that the model does not have.
func (s *Streams) DeliverAll() bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	found := false
	for _, st := range s.streams {
		for _, f := range []*Flow{st.ToServer, st.ToClient} {
			if f.deliver(-1) == nil {
				found = true
			}
		}
	}
	return found
}

// Partition stops all delivery and new connections between two nodes. Neither
// side gets an error, so only their timeouts notice.
func (s *Streams) Partition(a, b string) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.blocked[link(a, b)] = true
}

// Heal ends a partition.
func (s *Streams) Heal(a, b string) {
	s.mu.Lock()
	defer s.mu.Unlock()
	delete(s.blocked, link(a, b))
	s.changed.Broadcast()
}

// Partitioned reports whether delivery is stopped between two nodes.
func (s *Streams) Partitioned(a, b string) bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.blocked[link(a, b)]
}

// Close closes the listeners and breaks all connections.
func (s *Streams) Close() error {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.closed = true
	for _, l := range s.listeners {
		l.close()
	}
	for _, st := range s.streams {
		st.reset()
	}
	s.changed.Broadcast()
	return nil
}

// Open reports whether the connection has neither broken nor been closed by
// one of its sides.
func (st *Stream) Open() bool {
	st.net.mu.Lock()
	defer st.net.mu.Unlock()
	return st.open && !st.ToServer.readerOff && !st.ToClient.readerOff
}

// Reset breaks the connection for both sides. What is on its way is lost.
// Each side can still read what was delivered before, and then gets an error.
func (st *Stream) Reset() {
	st.net.mu.Lock()
	defer st.net.mu.Unlock()
	st.reset()
}

func (st *Stream) reset() {
	st.open = false
	for _, f := range []*Flow{st.ToServer, st.ToClient} {
		f.held, f.heldEnd = nil, false
		f.arrived.Broadcast()
	}
}

// Pending returns a copy of the bytes on their way.
func (f *Flow) Pending() []byte {
	f.stream.net.mu.Lock()
	defer f.stream.net.mu.Unlock()
	return bytes.Clone(f.held)
}

// Closing reports whether the writer has closed its side and the reader does
// not know yet. Deliver passes that on too.
func (f *Flow) Closing() bool {
	f.stream.net.mu.Lock()
	defer f.stream.net.mu.Unlock()
	return f.heldEnd
}

// Deliver lets the reader have everything written so far. If the reader has
// closed the connection, the writer finds it broken, as with TCP.
func (f *Flow) Deliver() error {
	f.stream.net.mu.Lock()
	defer f.stream.net.mu.Unlock()
	return f.deliver(-1)
}

// DeliverBytes delivers only the next n bytes.
func (f *Flow) DeliverBytes(n int) error {
	f.stream.net.mu.Lock()
	defer f.stream.net.mu.Unlock()
	if n < 1 || n > len(f.held) {
		return fmt.Errorf("simnet: cannot deliver %d of %d bytes on connection %d", n, len(f.held), f.stream.ID)
	}
	return f.deliver(n)
}

// deliver passes on n bytes, or everything if n is negative.
func (f *Flow) deliver(n int) error {
	st := f.stream
	switch {
	case !st.open:
		return fmt.Errorf("simnet: connection %d is broken", st.ID)
	case st.net.blocked[link(st.From, st.To)]:
		return fmt.Errorf("simnet: connection %d blocked by partition", st.ID)
	case len(f.held) == 0 && !f.heldEnd:
		return fmt.Errorf("simnet: nothing is on its way on connection %d", st.ID)
	}
	if n < 0 {
		n = len(f.held)
	}
	if n > 0 && f.readerOff {
		st.reset()
		return nil
	}
	f.ready = append(f.ready, f.held[:n]...)
	f.held = f.held[n:]
	if len(f.held) == 0 && f.heldEnd {
		f.heldEnd, f.ended = false, true
	}
	f.arrived.Broadcast()
	return nil
}

type streamListener struct {
	net     *Streams
	name    string
	queue   []*streamConn
	waiting *sync.Cond
	closed  bool
}

func (l *streamListener) Addr() net.Addr { return Addr(l.name) }

func (l *streamListener) Accept() (net.Conn, error) {
	l.net.mu.Lock()
	defer l.net.mu.Unlock()
	for len(l.queue) == 0 && !l.closed {
		l.waiting.Wait()
	}
	if l.closed {
		return nil, &net.OpError{Op: "accept", Net: "simnet", Addr: l.Addr(), Err: net.ErrClosed}
	}
	c := l.queue[0]
	l.queue = l.queue[1:]
	return c, nil
}

func (l *streamListener) Close() error {
	l.net.mu.Lock()
	defer l.net.mu.Unlock()
	if l.closed {
		return &net.OpError{Op: "close", Net: "simnet", Addr: l.Addr(), Err: net.ErrClosed}
	}
	l.close()
	return nil
}

func (l *streamListener) close() {
	l.closed = true
	delete(l.net.listeners, l.name)
	for _, c := range l.queue {
		c.in.stream.reset()
	}
	l.queue = nil
	l.waiting.Broadcast()
}

// streamConn is one side of a Stream.
type streamConn struct {
	in, out       *Flow
	local, remote Addr
	clock         *simclock.Clock
	// net.mu protects the rest.
	closed      bool
	writeClosed bool
	read, write streamDeadline
}

type streamDeadline struct {
	stop    func()
	expired bool
	arming  int // Tells an old timer from the current one.
}

func (c *streamConn) LocalAddr() net.Addr  { return c.local }
func (c *streamConn) RemoteAddr() net.Addr { return c.remote }

func (c *streamConn) fail(op string, err error) error {
	return &net.OpError{Op: op, Net: "simnet", Source: c.local, Addr: c.remote, Err: err}
}

func (c *streamConn) Read(b []byte) (int, error) {
	mu := &c.in.stream.net.mu
	mu.Lock()
	defer mu.Unlock()
	for {
		switch {
		case c.closed:
			return 0, c.fail("read", net.ErrClosed)
		case c.read.expired:
			return 0, c.fail("read", os.ErrDeadlineExceeded)
		case len(b) == 0:
			return 0, nil
		case len(c.in.ready) > 0:
			n := copy(b, c.in.ready)
			c.in.ready = c.in.ready[n:]
			return n, nil
		case c.in.ended:
			return 0, io.EOF
		case !c.in.stream.open:
			return 0, c.fail("read", syscall.ECONNRESET)
		}
		c.in.arrived.Wait()
	}
}

// Write never blocks, because there is no limit on what is on its way.
func (c *streamConn) Write(b []byte) (int, error) {
	mu := &c.out.stream.net.mu
	mu.Lock()
	defer mu.Unlock()
	switch {
	case c.closed:
		return 0, c.fail("write", net.ErrClosed)
	case c.write.expired:
		return 0, c.fail("write", os.ErrDeadlineExceeded)
	case !c.out.stream.open || c.writeClosed:
		return 0, c.fail("write", syscall.EPIPE)
	}
	c.out.held = append(c.out.held, b...)
	return len(b), nil
}

// CloseWrite ends one direction, like net.TCPConn.CloseWrite.
func (c *streamConn) CloseWrite() error {
	mu := &c.out.stream.net.mu
	mu.Lock()
	defer mu.Unlock()
	if c.closed {
		return c.fail("close", net.ErrClosed)
	}
	c.endWrites()
	return nil
}

func (c *streamConn) endWrites() {
	if !c.writeClosed && c.out.stream.open {
		c.out.heldEnd = true
	}
	c.writeClosed = true
}

// Close leaves what was written on its way, as TCP does. If the other side has
// something on its way too, the connection breaks when that is delivered.
func (c *streamConn) Close() error {
	mu := &c.out.stream.net.mu
	mu.Lock()
	defer mu.Unlock()
	if c.closed {
		return c.fail("close", net.ErrClosed)
	}
	c.closed = true
	c.endWrites()
	c.in.readerOff = true
	c.in.ready = nil
	c.disarm(&c.read)
	c.disarm(&c.write)
	c.in.arrived.Broadcast()
	return nil
}

func (c *streamConn) SetDeadline(t time.Time) error {
	return errors.Join(c.SetReadDeadline(t), c.SetWriteDeadline(t))
}
func (c *streamConn) SetReadDeadline(t time.Time) error  { return c.arm(&c.read, t) }
func (c *streamConn) SetWriteDeadline(t time.Time) error { return c.arm(&c.write, t) }

func (c *streamConn) disarm(d *streamDeadline) {
	if d.stop != nil {
		d.stop()
	}
	*d = streamDeadline{arming: d.arming + 1}
}

func (c *streamConn) arm(d *streamDeadline, t time.Time) error {
	mu := &c.in.stream.net.mu
	mu.Lock()
	defer mu.Unlock()
	if c.closed {
		return c.fail("set", net.ErrClosed)
	}
	c.disarm(d)
	if t.IsZero() {
		return nil
	}
	arming := d.arming
	expire := func() {
		mu.Lock()
		defer mu.Unlock()
		if d.arming == arming {
			d.expired = true
			c.in.arrived.Broadcast()
		}
	}
	if c.clock != nil {
		timer, err := c.clock.AtFunc(t, expire)
		if err != nil {
			return c.fail("set", err)
		}
		if timer != nil {
			d.stop = func() { timer.Stop() }
			return nil
		}
	} else if wait := time.Until(t); wait > 0 {
		timer := time.AfterFunc(wait, expire)
		d.stop = func() { timer.Stop() }
		return nil
	}
	d.expired = true
	c.in.arrived.Broadcast()
	return nil
}
