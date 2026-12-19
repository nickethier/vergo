package fenced

import (
	"testing"
	"testing/synctest"
	"time"
)

// A renewal may be delivered again after restart. A delayed write can
// still arrive after expiry and even after another lease has been issued.
func TestRenewalRecoveryAndFenceArrival(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		var d driver
		must := func(err error) {
			t.Helper()
			if err != nil {
				t.Fatal(err)
			}
		}
		defer func() { must(d.Close()) }()
		must(d.Reset(t.Context()))
		must(d.a.Acquire())
		must(d.deliver(1))
		must(d.deliver(2))
		must(d.a.Renew())
		retry, err := d.wire.Duplicate(3)
		must(err)
		must(d.deliver(3))
		must(d.crash())
		must(d.restart())
		must(d.deliver(retry))
		if l := d.lease.Durable(); l.Until != 4 || l.Renewed != 1 {
			t.Fatalf("reapplied renewal %+v", l)
		}
		must(d.a.Write())
		old := d.wire.NextID() - 1
		delayed, err := d.wire.Duplicate(old)
		must(err)
		must(d.clock.Advance(4 * time.Second))
		must(d.b.Acquire())
		must(d.deliver(d.wire.NextID() - 1))
		must(d.deliver(d.wire.NextID() - 1))
		if d.b.token.Load() != 2 {
			t.Fatal("new lease missing")
		}
		must(d.deliver(old))
		if d.data.Durable() != (Resource{High: 1, Writes: 1}) {
			t.Fatal("expired token should work before the fence arrives")
		}
		must(d.b.Write())
		must(d.deliver(d.wire.NextID() - 1))
		must(d.deliver(delayed))
		if r := d.data.Durable(); r != (Resource{High: 2, Writes: 2, Rejected: 1}) {
			t.Fatalf("bad fence %+v", r)
		}
	})
}

func TestMalformedPackets(t *testing.T) {
	for _, p := range [][]byte{nil, {1}, {0, 0, 0, 0, 0, 0, 0, 0, 1}, {1, 0, 0, 0, 0, 0, 0, 0, 1}, {2, 0, 0, 0, 0, 0, 0, 0, 0}, {1, 0, 0, 0, 0, 0, 0, 0, 0, 0}} {
		if _, _, ok := decode(p); ok {
			t.Errorf("accepted %v", p)
		}
	}
}

// Move wall time past the deadline while elapsed time is still zero.
// Switching clients here makes a premature handoff externally visible.
func TestNoHandoffOnWallJump(t *testing.T) {
	for _, fault := range []string{"", "clock"} {
		synctest.Test(t, func(t *testing.T) {
			d := driver{fault: fault}
			must := func(err error) {
				t.Helper()
				if err != nil {
					t.Fatal(err)
				}
			}
			defer func() { must(d.Close()) }()
			must(d.Reset(t.Context()))
			must(d.a.Acquire())
			must(d.deliver(1))
			must(d.deliver(2))
			must(d.clock.Adjust(3 * time.Second))
			must(d.b.Acquire())
			must(d.deliver(3))
			l := d.lease.Durable()
			if d.now() != 0 || d.a.token.Load() != 1 {
				t.Fatal("invalid initial grant or elapsed time")
			}
			if fault == "" {
				if l.Owner != "a" || l.Epoch != 1 || len(d.wire.Pending()) != 0 {
					t.Fatalf("premature grant %+v", l)
				}
			} else {
				must(d.deliver(4))
				if l.Owner != "b" || d.b.token.Load() != 2 {
					t.Fatal("wall-time fault did not cause early handoff")
				}
			}
		})
	}
}
