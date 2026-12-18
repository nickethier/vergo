package simnet_test

import (
	"slices"
	"sync"
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/pkg/simnet"
)

func TestReorderAndPartition(t *testing.T) {
	var r simnet.Router[string]
	if r.NextID() != 1 {
		t.Fatal("first ID")
	}
	a := r.Send("A", "B", "request")
	b := r.Send("A", "B", "later")
	r.Partition("A", "B")
	if !r.Partitioned("B", "A") {
		t.Fatal("partition must be symmetric")
	}
	c, err := r.Duplicate(a)
	if err != nil || c != 3 {
		t.Fatal(c, err)
	}
	d := r.Send("B", "A", "response")
	for _, id := range []int{a, b, c, d} {
		if _, err := r.Deliver(id); err == nil {
			t.Fatal("delivered blocked message", id)
		}
	}
	if _, err := r.Deliver(r.Send("A", "C", "unrelated")); err != nil {
		t.Fatal(err)
	}
	if err := r.Drop(d); err != nil {
		t.Fatal(err)
	}
	if err := r.Drop(d); err == nil {
		t.Fatal("dropped missing message")
	}
	if _, err := r.Duplicate(d); err == nil {
		t.Fatal("duplicated missing message")
	}
	if _, err := r.Deliver(d); err == nil {
		t.Fatal("delivered missing message")
	}
	if r.NextID() != 6 {
		t.Fatal("ID drift")
	}
	want := []simnet.Envelope[string]{
		{ID: a, From: "A", To: "B", Body: "request"},
		{ID: b, From: "A", To: "B", Body: "later"},
		{ID: c, From: "A", To: "B", Body: "request"},
	}
	r.Pending()[0].Body = "edited snapshot"
	if got := r.Pending(); !slices.Equal(got, want) {
		t.Fatal(got)
	}
	r.Heal("B", "A")
	for _, e := range []simnet.Envelope[string]{want[2], want[1], want[0]} {
		if got, err := r.Deliver(e.ID); err != nil || got != e {
			t.Fatal(got, err)
		}
	}
	if len(r.Pending()) != 0 {
		t.Fatal("undelivered messages")
	}
}

func TestSyncCrash(t *testing.T) {
	s := simnet.NewStore(slices.Clone[[]byte])
	buf := []byte{1}
	s.Write(buf)
	s.Crash()
	if s.Read() != nil {
		t.Fatal("unsynced write survived")
	}
	s.Write(buf)
	buf[0] = 2
	s.Sync()
	s.Read()[0] = 3
	s.Durable()[0] = 4
	s.Write(buf)
	if s.Read()[0] != 2 || s.Durable()[0] != 1 {
		t.Fatal("aliased snapshots")
	}
	s.Crash()
	if s.Read()[0] != 1 {
		t.Fatal("lost durable data")
	}
}

func TestFixedSkew(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		a, b := simnet.Clock{Offset: 30 * time.Millisecond}, simnet.Clock{Offset: -20 * time.Millisecond}
		start := a.Now()
		if start.Sub(b.Now()) != 50*time.Millisecond {
			t.Fatal("wrong skew")
		}
		timer := time.NewTimer(a.Until(start.Add(time.Second)))
		defer timer.Stop()
		tick := <-timer.C
		if tick.Sub(start) != 970*time.Millisecond || a.Now().Sub(start) != time.Second || a.Now().Sub(b.Now()) != 50*time.Millisecond {
			t.Fatal("unexpected timer or clock")
		}
	})
}

func TestStopWithPendingMessages(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		var r simnet.Router[int]
		var workers sync.WaitGroup
		stop := make(chan struct{})
		for _, node := range []string{"A", "B", "C"} {
			workers.Go(func() {
				timer := time.NewTimer(time.Hour)
				defer timer.Stop()
				r.Send(node, "coordinator", 1)
				select {
				case <-stop:
				case <-timer.C:
					t.Error("unexpected timeout")
				}
			})
		}
		defer workers.Wait()
		defer close(stop)
		synctest.Wait()
		if len(r.Pending()) != 3 {
			t.Fatal("pending messages")
		}
		// Model a mismatch before any messages can be delivered.
	})
}

// BenchmarkRouter measures the seam alone, excluding bubbles and driver costs.
func BenchmarkRouter(b *testing.B) {
	for b.Loop() {
		var r simnet.Router[int]
		for i := range 20 {
			id := r.Send("coordinator", "worker", i)
			if _, err := r.Deliver(id); err != nil {
				b.Fatal(err)
			}
		}
	}
}
