package fenced

import (
	"math"
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/examples/distributed/fenced/audit"
	"github.com/nickethier/vergo/pkg/trace"
)

// Record actual wire tokens and resource decisions. The schedule determines
// which datagram to deliver, but adds no cross-node ordering to the log.
func history(t *testing.T, fault string) *audit.Log {
	t.Helper()
	var log audit.Log
	synctest.Test(t, func(t *testing.T) {
		d := &driver{fault: fault}
		must := func(err error) {
			t.Helper()
			if err != nil {
				t.Fatal(err)
			}
		}
		defer func() { must(d.Close()) }()
		must(d.Reset(t.Context()))
		// Exactly one grant and one write per client. The pending packet
		// selected for observation must be the one just sent.
		last := func(want opcode, src, dst string) (int, uint64) {
			t.Helper()
			q := d.wire.Pending()
			if len(q) == 0 {
				t.Fatal("no packet")
			}
			p := q[len(q)-1]
			op, token, ok := decode(p.Body)
			if !ok || op != want || p.From != src || p.To != dst || p.ID != d.wire.NextID()-1 {
				t.Fatalf("unexpected packet %+v", p)
			}
			return p.ID, token
		}
		sendWrite := func(c *Client) int {
			t.Helper()
			who := c.Conn.LocalAddr().String()
			must(c.Acquire())
			req, _ := last(get, who, "issuer")
			must(d.deliver(req))
			reply, token := last(grant, "issuer", who)
			if d.lease.Durable().Epoch != token {
				t.Fatal("uncommitted grant")
			}
			log.Grant(who, token)
			must(d.deliver(reply))
			log.Learn(who, c.token.Load())
			must(c.Write())
			id, token := last(write, who, "resource")
			log.Write(who, token)
			return id
		}
		apply := func(id int) {
			t.Helper()
			for _, p := range d.wire.Pending() {
				if p.ID != id {
					continue
				}
				_, token, ok := decode(p.Body)
				if !ok {
					t.Fatal("invalid write")
				}
				before := d.data.Durable()
				must(d.deliver(id))
				after := d.data.Durable()
				if after.Writes+after.Rejected != before.Writes+before.Rejected+1 {
					t.Fatal("missing resource decision")
				}
				log.Apply(p.From, token, after.Writes > before.Writes)
				return
			}
			t.Fatalf("missing write %d", id)
		}
		d.wire.Partition("a", "resource")
		old := sendWrite(&d.a)
		must(d.crash())
		must(d.clock.Advance(2 * time.Second))
		must(d.restart())
		log.Restart()
		apply(sendWrite(&d.b))
		d.wire.Heal("a", "resource")
		apply(old)
	})
	return &log
}

func TestFencedMonitor(t *testing.T) {
	l := history(t, "")
	r := trace.Monitor(t, l.Events(), l.Config())
	if !r.Exhausted || r.Orders != 21 {
		t.Fatalf("unexpected exploration %+v", r)
	}
	bad := history(t, "stale")
	r, err := trace.ExecuteMonitor(t, bad.Events(), bad.Config())
	if err != nil || r.Status != trace.StatusRefuted || len(r.Witness) == 0 || r.Witness[len(r.Witness)-1] != (trace.EventRef{Node: "resource", Seq: 2}) {
		t.Fatalf("expected stale acceptance at resource event 2: %+v, %v", r, err)
	}
}

func TestEpochExhaustion(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		var d driver
		defer func() {
			if err := d.Close(); err != nil {
				t.Error(err)
			}
		}()
		if err := d.Reset(t.Context()); err != nil {
			t.Fatal(err)
		}
		l := Lease{Epoch: math.MaxUint64}
		d.lease.Write(l)
		d.lease.Sync()
		if err := d.a.Acquire(); err != nil {
			t.Fatal(err)
		}
		if err := d.deliver(1); err != nil {
			t.Fatal(err)
		}
		if d.lease.Durable() != l || len(d.wire.Pending()) != 0 {
			t.Fatal("issuer reused an exhausted token")
		}
	})
}
