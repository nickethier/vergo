// Package simnet supplies test seams for message-driven services in a shared
// testing/synctest bubble. It starts no goroutines and opens no sockets.
//
// Have the driver deliver one envelope to its destination, then wait for the
// handler to finish or use synctest.Wait before inspecting the next state.
// Order concurrent sends explicitly when their relative IDs matter. Mutexes
// prevent data races but do not fix the order of racing calls.
package simnet

import (
	"fmt"
	"slices"
	"sync"
)

// Envelope identifies one transmission. A retransmission has a fresh ID,
// even when Body carries the same application request ID.
type Envelope[M any] struct {
	ID       int
	From, To string
	Body     M
}

// Router holds in-flight messages until the driver chooses their fate.
// Bodies must be immutable once sent. The zero value is a connected network.
// Do not copy a Router after first use.
type Router[M any] struct {
	mu      sync.Mutex
	last    int
	queue   map[int]Envelope[M]
	blocked map[[2]string]bool
}

// Send queues a message even across a partition. IDs start at one.
func (r *Router[M]) Send(from, to string, body M) int {
	r.mu.Lock()
	defer r.mu.Unlock()
	return r.enqueue(Envelope[M]{From: from, To: to, Body: body})
}

func (r *Router[M]) enqueue(e Envelope[M]) int {
	if r.queue == nil {
		r.queue = make(map[int]Envelope[M])
	}
	r.last++
	e.ID = r.last
	r.queue[e.ID] = e
	return e.ID
}

// Pending returns a snapshot in transmission order, including blocked messages.
func (r *Router[M]) Pending() []Envelope[M] {
	r.mu.Lock()
	defer r.mu.Unlock()
	out := make([]Envelope[M], 0, len(r.queue))
	for _, e := range r.queue {
		out = append(out, e)
	}
	slices.SortFunc(out, func(a, b Envelope[M]) int { return a.ID - b.ID })
	return out
}

// Deliver removes a message for dispatch by the driver. Reorder by delivering
// a later ID first. An unknown or partitioned message leaves the queue intact.
// The driver controls whether crashed nodes can be chosen for delivery.
func (r *Router[M]) Deliver(id int) (Envelope[M], error) {
	return r.deliver(id, nil)
}

// deliver lets a Network reject an unbound destination before dequeuing.
func (r *Router[M]) deliver(id int, bound func(string) bool) (Envelope[M], error) {
	r.mu.Lock()
	defer r.mu.Unlock()
	e, ok := r.queue[id]
	if !ok {
		return Envelope[M]{}, fmt.Errorf("simnet: no pending message %d", id)
	}
	if r.blocked[link(e.From, e.To)] {
		return Envelope[M]{}, fmt.Errorf("simnet: message %d blocked by partition", id)
	}
	if bound != nil && !bound(e.To) {
		return Envelope[M]{}, fmt.Errorf("simnet: no listener for %q", e.To)
	}
	delete(r.queue, id)
	return e, nil
}

// Drop discards a pending message, even across a partition.
func (r *Router[M]) Drop(id int) error {
	r.mu.Lock()
	defer r.mu.Unlock()
	if _, ok := r.queue[id]; !ok {
		return fmt.Errorf("simnet: no pending message %d", id)
	}
	delete(r.queue, id)
	return nil
}

// Duplicate queues another transmission of a pending message.
func (r *Router[M]) Duplicate(id int) (int, error) {
	r.mu.Lock()
	defer r.mu.Unlock()
	e, ok := r.queue[id]
	if !ok {
		return 0, fmt.Errorf("simnet: no pending message %d", id)
	}
	return r.enqueue(e), nil
}

func link(a, b string) [2]string {
	if b < a {
		a, b = b, a
	}
	return [2]string{a, b}
}

// Partition blocks delivery in both directions, including messages in flight.
func (r *Router[M]) Partition(a, b string) {
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.blocked == nil {
		r.blocked = make(map[[2]string]bool)
	}
	r.blocked[link(a, b)] = true
}

// Heal restores delivery eligibility in both directions.
func (r *Router[M]) Heal(a, b string) {
	r.mu.Lock()
	defer r.mu.Unlock()
	delete(r.blocked, link(a, b))
}

// Partitioned reports whether delivery is blocked between a and b.
func (r *Router[M]) Partitioned(a, b string) bool {
	r.mu.Lock()
	defer r.mu.Unlock()
	return r.blocked[link(a, b)]
}

// NextID reports the ID that the next Send or Duplicate would allocate.
func (r *Router[M]) NextID() int {
	r.mu.Lock()
	defer r.mu.Unlock()
	return r.last + 1
}
