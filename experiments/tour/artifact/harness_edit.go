package main

import (
	"fmt"
	"net"
	"sync"
	"sync/atomic"
	"time"

	fencedmiss "github.com/nickethier/vergo/experiments/tour/artifact/fencedmiss"
)

// runLeaseEdit drives the stop 3 Accept edit. The lease package is the pinned
// lease.go with its import pointed at the edited kernel.
func runLeaseEdit(sw leaseSwitch) (leaseRun, error) {
	start := time.Now()
	n := newSimnet()
	defer n.close()

	var clock atomic.Uint64
	leases := &memStore[fencedmiss.Lease]{}
	resources := &memStore[fencedmiss.Resource]{}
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
	run(func() error { return fencedmiss.Issue(issuerConn, leases, clock.Load) })

	var value atomic.Value
	value.Store("empty")
	if sw.Fence {
		run(func() error { return fencedmiss.Protect(resourceConn, resources) })
	} else {
		run(func() error { return acceptAllEdit(resourceConn, resources) })
	}

	clientA := &fencedmiss.Client{Conn: aConn, Issuer: addr("issuer"), Resource: addr("resource")}
	clientB := &fencedmiss.Client{Conn: bConn, Issuer: addr("issuer"), Resource: addr("resource")}
	run(clientA.Listen)
	run(clientB.Listen)

	out := leaseRun{Pause: sw.Pause, Acquire: sw.Acquire, Fence: sw.Fence, Edit: true}
	note := func(who, write, line string, stale bool) {
		r := resources.Read()
		lease := leases.Read()
		holder := lease.Owner
		out.Steps = append(out.Steps, leaseStep{
			Clock: clock.Load(), Who: who, Holder: holder,
			Write: write, Line: line, Stale: stale, High: r.High, Writes: r.Writes, Rejects: r.Rejected,
			Value: value.Load().(string),
		})
	}

	if err := acquireEdit(clientA, leases, "A"); err != nil {
		n.close()
		wg.Wait()
		return out, err
	}
	note("A", "A acquired token 1", fmt.Sprintf("Clock %d: A acquires token 1.", clock.Load()), false)

	n.hold("A")
	if err := writeEdit(clientA); err != nil {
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
		if err := waitWritesEdit(resources, 1); err != nil {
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
		if err := acquireEdit(clientB, leases, "B"); err != nil {
			n.close()
			wg.Wait()
			return out, err
		}
		note("B", "B acquired token 2", fmt.Sprintf("Clock %d: B acquires token 2.", clock.Load()), false)
		if err := writeEdit(clientB); err != nil {
			n.close()
			wg.Wait()
			return out, err
		}
		if err := waitAcceptedEdit(resources); err != nil {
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
		if err := waitSettledEdit(resources, before); err != nil {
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

func acceptAllEdit(c net.PacketConn, s *memStore[fencedmiss.Resource]) error {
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

func acquireEdit(c *fencedmiss.Client, leases *memStore[fencedmiss.Lease], who string) error {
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

func writeEdit(c *fencedmiss.Client) error {
	deadline := time.Now().Add(300 * time.Millisecond)
	for time.Now().Before(deadline) {
		if err := c.Write(); err == nil {
			return nil
		}
		time.Sleep(time.Millisecond)
	}
	return fmt.Errorf("write had no grant")
}

func waitWritesEdit(resources *memStore[fencedmiss.Resource], want uint64) error {
	deadline := time.Now().Add(300 * time.Millisecond)
	for time.Now().Before(deadline) {
		if resources.Read().Writes >= want {
			return nil
		}
		time.Sleep(time.Millisecond)
	}
	return fmt.Errorf("storage did not record the write")
}

func waitAcceptedEdit(resources *memStore[fencedmiss.Resource]) error {
	deadline := time.Now().Add(300 * time.Millisecond)
	for time.Now().Before(deadline) {
		if resources.Read().High >= 2 {
			return nil
		}
		time.Sleep(time.Millisecond)
	}
	return fmt.Errorf("B's write was not recorded")
}

func waitSettledEdit(resources *memStore[fencedmiss.Resource], before fencedmiss.Resource) error {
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
