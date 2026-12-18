package simnet_test

import (
	"errors"
	"net"
	"os"
	"sync"
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/pkg/simclock"
	"github.com/nickethier/vergo/pkg/simnet"
)

func listen(t *testing.T, wire *simnet.Network, name string, c *simclock.Clock) net.PacketConn {
	t.Helper()
	conn, err := wire.ListenPacket(name, c)
	if err != nil {
		t.Fatal(err)
	}
	return conn
}

func send(t *testing.T, c net.PacketConn, to net.Addr, data []byte) {
	t.Helper()
	if n, err := c.WriteTo(data, to); err != nil || n != len(data) {
		t.Fatalf("WriteTo = %d, %v", n, err)
	}
}

type result struct {
	data string
	from net.Addr
	err  error
}

func read(c net.PacketConn, size int) result {
	p := make([]byte, size)
	n, from, err := c.ReadFrom(p)
	return result{string(p[:n]), from, err}
}

// Establish reader order explicitly. synctest.Wait does not advance either clock.
func waiting(t *testing.T, c net.PacketConn) <-chan result {
	t.Helper()
	r := make(chan result, 1)
	go func() { r <- read(c, 32) }()
	synctest.Wait()
	if len(r) != 0 {
		t.Fatal("ReadFrom did not block")
	}
	return r
}

func checkPacket(t *testing.T, r result, from net.Addr, data string) {
	t.Helper()
	if r.err != nil || r.from != from || r.data != data {
		t.Fatalf("ReadFrom = %q, %v, %v; want %q from %v", r.data, r.from, r.err, data, from)
	}
}

func checkError(t *testing.T, got, want error) {
	t.Helper()
	if !errors.Is(got, want) {
		t.Fatalf("got %v, want %v", got, want)
	}
	if want == os.ErrDeadlineExceeded {
		var ne net.Error
		if !errors.As(got, &ne) || !ne.Timeout() {
			t.Fatalf("not a timeout: %v", got)
		}
	}
}

func TestDatagramFaults(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		wire := simnet.NewNetwork()
		defer wire.Close()
		a := listen(t, wire, "a", simclock.New(time.Now()))
		body := []byte("first")
		send(t, a, simnet.Addr("b"), body)
		body[0] = '!'
		if err := wire.Deliver(1); err == nil {
			t.Fatal("delivered to an unbound address")
		}
		b := listen(t, wire, "b", simclock.New(time.Now()))
		if b.LocalAddr().Network() != "simnet" || b.LocalAddr().String() != "b" {
			t.Fatal(b.LocalAddr())
		}
		send(t, a, b.LocalAddr(), []byte("second"))
		wire.Partition("b", "a")
		dup, err := wire.Duplicate(1)
		if err != nil || dup != 3 {
			t.Fatal(dup, err)
		}
		if !wire.Partitioned("a", "b") || wire.Deliver(dup) == nil {
			t.Fatal("partition lost")
		}
		send(t, b, a.LocalAddr(), []byte("drop"))
		checkError(t, wire.Drop(4), nil)
		pending := wire.Pending()
		if len(pending) != 3 || wire.NextID() != 5 {
			t.Fatal(pending)
		}
		pending[0].Body[0] = 'x'
		if string(pending[2].Body) != "first" {
			t.Fatal("aliased snapshot")
		}
		pending[2].Body[0] = 'y'
		wire.Heal("a", "b")
		for _, id := range []int{2, dup, 1} {
			checkError(t, wire.Deliver(id), nil)
		}
		checkPacket(t, read(b, 3), a.LocalAddr(), "sec")
		checkPacket(t, read(b, 32), a.LocalAddr(), "first")
		checkPacket(t, read(b, 32), a.LocalAddr(), "first")
		send(t, a, b.LocalAddr(), nil)
		checkError(t, wire.Deliver(5), nil)
		checkPacket(t, read(b, 0), a.LocalAddr(), "")
		if len(wire.Pending()) != 0 || wire.Deliver(1) == nil {
			t.Fatal("stale delivery")
		}
	})
}

func TestDeadlineTie(t *testing.T) {
	for _, order := range []string{"delivery", "expiry", "close"} {
		t.Run(order, func(t *testing.T) {
			synctest.Test(t, func(t *testing.T) {
				wire := simnet.NewNetwork()
				defer wire.Close()
				a := listen(t, wire, "a", simclock.New(time.Now()))
				clock := simclock.New(time.Now())
				b := listen(t, wire, "b", clock)
				first, second := waiting(t, b), waiting(t, b)
				checkError(t, b.SetReadDeadline(clock.Now().Add(time.Minute)), nil)
				send(t, a, b.LocalAddr(), []byte("hello"))
				checkError(t, clock.Advance(time.Minute), nil)
				rd, wr, err := wire.Deadlines("b")
				if err != nil || rd == (simclock.ID{}) || wr != (simclock.ID{}) {
					t.Fatal(rd, wr, err)
				}
				// No Wait between competing actions. The driver chooses priority.
				switch order {
				case "delivery":
					checkError(t, wire.Deliver(1), nil)
					checkError(t, clock.Fire(rd), nil)
					checkPacket(t, <-first, a.LocalAddr(), "hello")
					checkError(t, (<-second).err, os.ErrDeadlineExceeded)
				case "expiry":
					checkError(t, clock.Fire(rd), nil)
					checkError(t, wire.Deliver(1), nil)
					checkError(t, read(b, 32).err, os.ErrDeadlineExceeded)
					checkError(t, b.SetReadDeadline(time.Time{}), nil)
					checkError(t, (<-first).err, os.ErrDeadlineExceeded)
					checkError(t, (<-second).err, os.ErrDeadlineExceeded)
					checkPacket(t, read(b, 32), a.LocalAddr(), "hello")
				case "close":
					checkError(t, wire.Deliver(1), nil)
					checkError(t, clock.Close(), nil)
					checkError(t, clock.Fire(rd), simclock.ErrClosed)
					checkPacket(t, <-first, a.LocalAddr(), "hello")
					checkError(t, (<-second).err, net.ErrClosed)
				}
			})
		})
	}
}

func TestCombinedAndReplacedDeadlines(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		var wire simnet.Network
		defer wire.Close()
		clock := simclock.New(time.Now())
		c := listen(t, &wire, "c", clock)
		wait := waiting(t, c)
		start := clock.Now()
		checkError(t, c.SetDeadline(start.Add(time.Second)), nil)
		readID, writeID, err := wire.Deadlines("c")
		if err != nil || readID != writeID || readID == (simclock.ID{}) {
			t.Fatal(readID, writeID, err)
		}
		checkError(t, c.SetReadDeadline(start.Add(2*time.Second)), nil)
		checkError(t, clock.Advance(time.Second), nil)
		checkError(t, clock.Fire(writeID), nil)
		if n, err := c.WriteTo([]byte("failed"), c.LocalAddr()); n != 0 || !errors.Is(err, os.ErrDeadlineExceeded) {
			t.Fatal(n, err)
		}
		if wire.NextID() != 1 {
			t.Fatal("timed out write enqueued")
		}
		checkError(t, c.SetWriteDeadline(time.Time{}), nil)
		readID, _, _ = wire.Deadlines("c")
		checkError(t, clock.Advance(time.Second), nil)
		checkError(t, c.SetReadDeadline(clock.Now().Add(time.Minute)), nil)
		if clock.Fire(readID) == nil {
			t.Fatal("superseded read deadline fired")
		}
		if len(wait) != 0 {
			t.Fatal("reader woke early")
		}
		checkError(t, c.SetDeadline(clock.Now()), nil)
		checkError(t, (<-wait).err, os.ErrDeadlineExceeded)
		_, err = c.WriteTo(nil, c.LocalAddr())
		checkError(t, err, os.ErrDeadlineExceeded)
		checkError(t, c.SetDeadline(time.Time{}), nil)
		checkError(t, clock.Advance(time.Minute), nil)
		if len(clock.Eligible()) != 0 {
			t.Fatal("reset left active timer")
		}
		send(t, c, c.LocalAddr(), []byte("loopback"))
		checkError(t, wire.Deliver(1), nil)
		checkPacket(t, read(c, 12), c.LocalAddr(), "loopback")
	})
}

func TestRestartAndNetworkClose(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		wire := simnet.NewNetwork()
		clock := simclock.New(time.Now())
		a := listen(t, wire, "a", clock)
		b := listen(t, wire, "b", clock)
		send(t, a, b.LocalAddr(), []byte("queued locally"))
		checkError(t, wire.Deliver(1), nil)
		send(t, a, b.LocalAddr(), []byte("in flight"))
		checkError(t, b.SetDeadline(clock.Now().Add(time.Second)), nil)
		checkError(t, b.Close(), nil)
		if wire.Deliver(2) == nil {
			t.Fatal("delivery while down")
		}
		checkError(t, read(b, 32).err, net.ErrClosed)
		checkError(t, b.SetDeadline(time.Time{}), net.ErrClosed)
		_, err := b.WriteTo(nil, a.LocalAddr())
		checkError(t, err, net.ErrClosed)
		fresh := listen(t, wire, "b", simclock.New(time.Now()))
		checkError(t, b.Close(), net.ErrClosed)
		waiter := waiting(t, fresh)
		checkError(t, wire.Deliver(2), nil)
		checkPacket(t, <-waiter, a.LocalAddr(), "in flight")
		send(t, a, fresh.LocalAddr(), []byte("pending"))
		readA, readB := waiting(t, a), waiting(t, fresh)
		checkError(t, a.SetDeadline(clock.Now().Add(time.Second)), nil)
		checkError(t, wire.Close(), nil)
		checkError(t, (<-readA).err, net.ErrClosed)
		checkError(t, (<-readB).err, net.ErrClosed)
		checkError(t, clock.Advance(time.Second), nil)
		if len(clock.Eligible()) != 0 || len(wire.Pending()) != 0 {
			t.Fatal("leaked timers or traffic")
		}
		_, err = wire.ListenPacket("a", clock)
		checkError(t, err, net.ErrClosed)
		checkError(t, wire.Deliver(3), net.ErrClosed)
	})
}

func TestPacketErrors(t *testing.T) {
	wire := simnet.NewNetwork()
	defer wire.Close()
	clock := simclock.New(time.Unix(0, 0))
	c := listen(t, wire, "a", clock)
	for _, name := range []string{"", "a"} {
		if _, err := wire.ListenPacket(name, clock); err == nil {
			t.Fatal("accepted address", name)
		}
	}
	if _, err := wire.ListenPacket("b", nil); err == nil {
		t.Fatal("nil clock")
	}
	var invalid *simnet.Addr
	for _, addr := range []net.Addr{nil, invalid, simnet.Addr(""), &net.UDPAddr{}} {
		if _, err := c.WriteTo(nil, addr); err == nil {
			t.Fatal("accepted destination", addr)
		}
	}
	if wire.NextID() != 1 {
		t.Fatal("invalid write enqueued")
	}
	checkError(t, c.SetDeadline(time.Date(3000, 1, 1, 0, 0, 0, 0, time.UTC)), simclock.ErrOverflow)
	checkError(t, clock.Close(), nil)
	if _, err := wire.ListenPacket("b", clock); !errors.Is(err, net.ErrClosed) {
		t.Fatal(err)
	}
	fresh := listen(t, wire, "a", simclock.New(time.Now()))
	checkError(t, read(c, 1).err, net.ErrClosed)
	send(t, fresh, fresh.LocalAddr(), nil)
}

// Exercise unscheduled races separately. Only the serialized tests above
// require a particular winner among competing service actions.
func TestPacketConcurrentClose(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		wire := simnet.NewNetwork()
		c := simclock.New(time.Now())
		p := listen(t, wire, "a", c)
		send(t, p, p.LocalAddr(), []byte{1})
		checkError(t, p.SetDeadline(c.Now().Add(time.Second)), nil)
		checkError(t, c.Advance(time.Second), nil)
		id, _, _ := wire.Deadlines("a")
		var wg sync.WaitGroup
		for range 8 {
			wg.Go(func() { read(p, 1) })
			wg.Go(func() { p.WriteTo([]byte{0}, p.LocalAddr()) })
			wg.Go(func() { p.SetDeadline(c.Now().Add(time.Second)) })
			wg.Go(func() { wire.Pending() })
		}
		wg.Go(func() { wire.Deliver(1) })
		wg.Go(func() { c.Fire(id) })
		wg.Go(func() { p.Close() })
		wg.Go(func() { wire.Close() })
		wg.Go(func() { c.Close() })
		wg.Wait()
	})
}
