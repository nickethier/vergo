package main

import (
	"fmt"
	"net"
	"sync"
	"sync/atomic"
	"time"

	"github.com/nickethier/vergo/experiments/tour/artifact/fenced"
)

// The scenario harness is tour code. It drives the vendored fenced package
// with a simulated clock and in-memory delivery. It runs no visitor code.

type leaseSwitch struct {
	Pause   bool
	Acquire bool
	Fence   bool
	Edit    bool
}

type leaseStep struct {
	Clock   uint64
	Who     string
	TokenA  uint64
	TokenB  uint64
	Holder  string
	Write   string
	Line    string
	Stale   bool
	High    uint64
	Writes  uint64
	Rejects uint64
	Value   string
}

type leaseRun struct {
	Pause    bool
	Acquire  bool
	Fence    bool
	Edit     bool
	Explain  string
	Steps    []leaseStep
	Value    string
	Verdict  string
	Intact   bool
	High     uint64
	Writes   uint64
	Rejected uint64
	Millis   int64
}

func yesNo(v string, fallback bool) bool {
	switch v {
	case "yes", "on", "1":
		return true
	case "no", "off", "0":
		return false
	default:
		return fallback
	}
}

func runLease(sw leaseSwitch) (leaseRun, error) {
	if sw.Edit {
		return runLeaseEdit(sw)
	}
	start := time.Now()
	n := newSimnet()
	defer n.close()

	var clock atomic.Uint64
	leases := &memStore[fenced.Lease]{}
	resources := &memStore[fenced.Resource]{}
	issuerConn := n.conn("issuer")
	resourceConn := n.conn("resource")
	aConn := n.conn("A")
	bConn := n.conn("B")

	var wg sync.WaitGroup
	run := func(fn func() error) {
		wg.Add(1)
		go func() {
			defer wg.Done()
			_ = fn()
		}()
	}
	run(func() error { return fenced.Issue(issuerConn, leases, clock.Load) })

	var value atomic.Value
	value.Store("empty")
	if sw.Fence {
		run(func() error { return fenced.Protect(resourceConn, resources) })
	} else {
		run(func() error { return acceptAll(resourceConn, resources) })
	}

	clientA := &fenced.Client{Conn: aConn, Issuer: addr("issuer"), Resource: addr("resource")}
	clientB := &fenced.Client{Conn: bConn, Issuer: addr("issuer"), Resource: addr("resource")}
	run(clientA.Listen)
	run(clientB.Listen)

	out := leaseRun{Pause: sw.Pause, Acquire: sw.Acquire, Fence: sw.Fence, Edit: sw.Edit}
	note := func(who, write, line string, stale bool) {
		r := resources.Read()
		lease := leases.Read()
		out.Steps = append(out.Steps, leaseStep{
			Clock: clock.Load(), Who: who, Holder: lease.Owner,
			TokenA: leaseToken(lease, "A"), TokenB: leaseToken(lease, "B"),
			Write: write, Line: line, Stale: stale, High: r.High, Writes: r.Writes, Rejects: r.Rejected,
			Value: value.Load().(string),
		})
	}

	if err := acquire(clientA, leases, "A"); err != nil {
		n.close()
		wg.Wait()
		return out, err
	}
	note("A", "A acquired token 1", fmt.Sprintf("Clock %d: A acquires token 1.", clock.Load()), false)

	n.hold("A")
	if err := writeWhenGranted(clientA); err != nil {
		n.close()
		wg.Wait()
		return out, err
	}
	note("A", "A sent a write", fmt.Sprintf("Clock %d: A writes with token 1. The harness holds the packet.", clock.Load()), false)

	if sw.Pause {
		clock.Store(2)
		note("clock", "A paused", fmt.Sprintf("Clock %d: A pauses. The lease expires.", clock.Load()), false)
	} else {
		n.release("A")
		if err := waitWrites(resources, 1); err != nil {
			n.close()
			wg.Wait()
			return out, err
		}
		if resources.Read().Writes == 1 {
			value.Store("from A")
		}
		note("storage", "A write arrived", fmt.Sprintf("Clock %d: A writes with token 1. Accepted. Storage holds from A.", clock.Load()), false)
	}

	if sw.Acquire {
		if !sw.Pause {
			clock.Store(2)
			note("clock", "lease expired", fmt.Sprintf("Clock %d: the lease expires before B asks.", clock.Load()), false)
		}
		if err := acquire(clientB, leases, "B"); err != nil {
			n.close()
			wg.Wait()
			return out, err
		}
		note("B", "B acquired token 2", fmt.Sprintf("Clock %d: B acquires token 2.", clock.Load()), false)
		if err := writeWhenGranted(clientB); err != nil {
			n.close()
			wg.Wait()
			return out, err
		}
		if err := waitWrites(resources, resources.Read().Writes+1); err != nil {
			// waitWrites checks an absolute count; recompute below
		}
		if err := waitAccepted(resources, "B"); err != nil {
			n.close()
			wg.Wait()
			return out, err
		}
		value.Store("from B")
		note("storage", "B write arrived", fmt.Sprintf("Clock %d: B writes with token 2. Accepted. Storage holds from B.", clock.Load()), false)
	}

	if sw.Pause {
		before := resources.Read()
		n.release("A")
		if err := waitSettled(resources, before); err != nil {
			n.close()
			wg.Wait()
			return out, err
		}
		after := resources.Read()
		if after.Writes > before.Writes {
			value.Store("from A")
			note("storage", "delayed write accepted", fmt.Sprintf("Clock %d: A's delayed write with token 1. Accepted. Storage holds from A.", clock.Load()), true)
		} else {
			note("storage", "delayed write rejected", fmt.Sprintf("Clock %d: A's delayed write with token 1. Rejected. Storage still holds %s.", clock.Load(), value.Load().(string)), true)
		}
	}

	n.close()
	wg.Wait()

	final := resources.Read()
	out.Value = value.Load().(string)
	out.High = final.High
	out.Writes = final.Writes
	out.Rejected = final.Rejected
	out.Intact = !(sw.Pause && sw.Acquire && out.Value == "from A")
	if out.Intact {
		out.Verdict = "value intact"
	} else {
		out.Verdict = "corrupted"
	}
	out.Explain = leaseExplain(sw, out)
	out.Millis = time.Since(start).Milliseconds()
	return out, nil
}

func leaseExplain(sw leaseSwitch, out leaseRun) string {
	var s string
	switch {
	case sw.Pause && sw.Acquire && sw.Fence:
		s = "A paused, B wrote with token 2, and fencing rejected A's older token 1. Storage still holds from B."
	case sw.Pause && sw.Acquire && !sw.Fence:
		s = "A paused and B wrote, but fencing was off, so the harness accepted A's late token 1 and storage now holds from A."
	case sw.Pause && !sw.Acquire:
		s = "A paused and B never wrote. A's late write was the only value, so fencing had no newer token to protect."
	case !sw.Pause && sw.Acquire:
		s = "A wrote before the lease expired. B later wrote with token 2. A's write was not stale, so fencing did not change the result."
	default:
		s = "Only A wrote, and the lease was still held. Fencing had no stale write to reject."
	}
	if sw.Edit {
		s += " The Accept edit from stop 3 only rejects token 4 when the high token is 4. This schedule never issues token 4, so the outcome matches the original Accept."
	}
	return s
}

func leaseToken(l fenced.Lease, who string) uint64 {
	if l.Owner == who {
		return l.Epoch
	}
	return 0
}

func acquire(c *fenced.Client, leases *memStore[fenced.Lease], who string) error {
	if err := c.Acquire(); err != nil {
		return err
	}
	deadline := time.Now().Add(300 * time.Millisecond)
	for time.Now().Before(deadline) {
		if leases.Read().Owner == who {
			return nil
		}
		time.Sleep(time.Millisecond)
	}
	return fmt.Errorf("%s did not receive a lease", who)
}

func writeWhenGranted(c *fenced.Client) error {
	deadline := time.Now().Add(300 * time.Millisecond)
	for time.Now().Before(deadline) {
		err := c.Write()
		if err == nil {
			return nil
		}
		time.Sleep(time.Millisecond)
	}
	return fmt.Errorf("write had no grant")
}

func waitWrites(resources *memStore[fenced.Resource], want uint64) error {
	deadline := time.Now().Add(300 * time.Millisecond)
	for time.Now().Before(deadline) {
		if resources.Read().Writes >= want {
			return nil
		}
		time.Sleep(time.Millisecond)
	}
	return fmt.Errorf("storage did not record the write")
}

func waitAccepted(resources *memStore[fenced.Resource], who string) error {
	_ = who
	before := resources.Read().Writes
	deadline := time.Now().Add(300 * time.Millisecond)
	for time.Now().Before(deadline) {
		if resources.Read().Writes > before || resources.Read().High >= 2 {
			return nil
		}
		time.Sleep(time.Millisecond)
	}
	return fmt.Errorf("B's write was not recorded")
}

func waitSettled(resources *memStore[fenced.Resource], before fenced.Resource) error {
	deadline := time.Now().Add(300 * time.Millisecond)
	for time.Now().Before(deadline) {
		now := resources.Read()
		if now.Writes > before.Writes || now.Rejected > before.Rejected {
			return nil
		}
		time.Sleep(time.Millisecond)
	}
	return fmt.Errorf("delayed write was not decided")
}

// acceptAll is tour harness code used only when the fencing switch is off.
// The real Protect always calls kernel.Accept.
func acceptAll(c net.PacketConn, s *memStore[fenced.Resource]) error {
	buf := make([]byte, 16)
	for {
		n, _, err := c.ReadFrom(buf)
		if err != nil {
			return err
		}
		if n != 9 || buf[0] != 4 {
			continue
		}
		token := uint64(buf[8]) | uint64(buf[7])<<8 | uint64(buf[6])<<16 | uint64(buf[5])<<24 | uint64(buf[4])<<32 | uint64(buf[3])<<40 | uint64(buf[2])<<48 | uint64(buf[1])<<56
		r := s.Read()
		if token > r.High {
			r.High = token
		}
		r.Writes++
		s.Write(r)
		s.Sync()
	}
}

type memStore[T any] struct {
	mu sync.Mutex
	v  T
}

func (s *memStore[T]) Read() T {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.v
}

func (s *memStore[T]) Write(v T) {
	s.mu.Lock()
	s.v = v
	s.mu.Unlock()
}

func (s *memStore[T]) Sync() {}

type addr string

func (a addr) Network() string { return "tour" }
func (a addr) String() string  { return string(a) }

type datagram struct {
	from net.Addr
	data []byte
}

type simconn struct {
	name   string
	in     chan datagram
	closed chan struct{}
	net    *simnet
}

func (c *simconn) ReadFrom(p []byte) (int, net.Addr, error) {
	select {
	case <-c.closed:
		return 0, nil, net.ErrClosed
	case d := <-c.in:
		return copy(p, d.data), d.from, nil
	}
}

func (c *simconn) WriteTo(p []byte, to net.Addr) (int, error) {
	c.net.send(c.name, to.String(), p)
	return len(p), nil
}

func (c *simconn) Close() error                     { return nil }
func (c *simconn) LocalAddr() net.Addr              { return addr(c.name) }
func (c *simconn) SetDeadline(time.Time) error      { return nil }
func (c *simconn) SetReadDeadline(time.Time) error  { return nil }
func (c *simconn) SetWriteDeadline(time.Time) error { return nil }

type simnet struct {
	mu     sync.Mutex
	conns  map[string]*simconn
	held    map[string][]heldPacket
	holding map[string]bool
	closed bool
}

type heldPacket struct {
	from, to string
	data     []byte
}

func newSimnet() *simnet {
	return &simnet{conns: map[string]*simconn{}, held: map[string][]heldPacket{}, holding: map[string]bool{}}
}

func (n *simnet) conn(name string) *simconn {
	c := &simconn{name: name, in: make(chan datagram, 8), closed: make(chan struct{}), net: n}
	n.conns[name] = c
	return c
}

func (n *simnet) hold(from string) {
	n.mu.Lock()
	n.holding[from] = true
	n.mu.Unlock()
}

func (n *simnet) release(from string) {
	n.mu.Lock()
	pending := n.held[from]
	n.held[from] = nil
	n.holding[from] = false
	n.mu.Unlock()
	for _, p := range pending {
		n.deliver(p.from, p.to, p.data)
	}
}

func (n *simnet) send(from, to string, p []byte) {
	n.mu.Lock()
	if n.holding[from] && to == "resource" {
		cp := append([]byte(nil), p...)
		n.held[from] = append(n.held[from], heldPacket{from: from, to: to, data: cp})
		n.mu.Unlock()
		return
	}
	n.mu.Unlock()
	n.deliver(from, to, p)
}

func (n *simnet) deliver(from, to string, p []byte) {
	n.mu.Lock()
	c := n.conns[to]
	closed := n.closed
	n.mu.Unlock()
	if c == nil || closed {
		return
	}
	cp := append([]byte(nil), p...)
	select {
	case c.in <- datagram{from: addr(from), data: cp}:
	case <-c.closed:
	}
}

func (n *simnet) close() {
	n.mu.Lock()
	if n.closed {
		n.mu.Unlock()
		return
	}
	n.closed = true
	for _, c := range n.conns {
		close(c.closed)
	}
	n.mu.Unlock()
}
