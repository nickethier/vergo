package qe_test

import (
	"context"
	"errors"
	"fmt"
	"sync"
	"sync/atomic"
	"time"

	"github.com/nickethier/vergo/research/quint/fixtures/lease"
	"github.com/nickethier/vergo/research/quint/fixtures/transfer"
	"github.com/nickethier/vergo/research/quint/fixtures/workqueue"
	"github.com/nickethier/vergo/research/quint/tracks/qe-randomized-mbt/itf"
	"github.com/nickethier/vergo/research/quint/tracks/qe-randomized-mbt/mbt"
)

// ---------------------------------------------------------------- C1 transfer

type transferState struct {
	A         uint64            `json:"a"`
	B         uint64            `json:"b"`
	Reserved  uint64            `json:"reserved"`
	Pending   map[string]uint64 `json:"pending"`
	Committed map[string]bool   `json:"committed"`
	Ok        bool              `json:"ok"`
}

type transferDriver struct {
	variant transfer.Variant
	ledger  *transfer.Ledger
	ok      bool
}

func (d *transferDriver) Reset(p itf.Picks) error {
	r := p.Reader()
	a0, b0 := r.Uint64("a0"), r.Uint64("b0")
	d.ledger, d.ok = transfer.NewVariant(a0, b0, d.variant), false
	return r.Err()
}

func (d *transferDriver) Step(action string, p itf.Picks) error {
	r := p.Reader()
	switch action {
	case "reserve":
		id, n := r.String("id"), r.Uint64("amount")
		if err := r.Err(); err != nil {
			return err
		}
		d.ok = d.ledger.Reserve(id, n)
	case "commit":
		id := r.String("cid")
		if err := r.Err(); err != nil {
			return err
		}
		d.ok = d.ledger.Commit(id)
	case "abort":
		id := r.String("aid")
		if err := r.Err(); err != nil {
			return err
		}
		d.ok = d.ledger.Abort(id)
	default:
		return fmt.Errorf("unknown action %q", action)
	}
	return nil
}

func (d *transferDriver) Snapshot() transferState {
	s := d.ledger.Snapshot()
	return transferState{s.Pool.A, s.Pool.B, s.Reserved, s.Pending, s.Committed, d.ok}
}

func (d *transferDriver) Close() {}

// ---------------------------------------------------------------- C3 lease

type leaseState struct {
	Now           int64  `json:"now"`
	HasActive     bool   `json:"hasActive"`
	ActiveOwner   string `json:"activeOwner"`
	ActiveToken   uint64 `json:"activeToken"`
	NextToken     uint64 `json:"nextToken"`
	StoreHasValue bool   `json:"storeHasValue"`
	StoreValue    int    `json:"storeValue"`
	StoreMaxToken uint64 `json:"storeMaxToken"`
	Ok            bool   `json:"ok"`
}

// leaseObserved lists the model variables the Coordinator can expose; `held`
// (an expired lease the coordinator still remembers) is hidden model state.
var leaseObserved = []string{"now", "hasActive", "activeOwner", "activeToken", "nextToken",
	"storeHasValue", "storeValue", "storeMaxToken", "ok"}

type leaseDriver struct {
	variant lease.Variant
	c       *lease.Coordinator
	start   time.Time // bubble clock at Reset; model `now` is whole seconds since then
	ok      bool
}

func (d *leaseDriver) Reset(itf.Picks) error {
	d.c, d.start, d.ok = lease.NewVariant(d.variant), time.Now(), false
	return nil
}

func (d *leaseDriver) Step(action string, p itf.Picks) error {
	r := p.Reader()
	sec := func(n int) time.Duration { return time.Duration(n) * time.Second }
	switch action {
	case "acquire":
		owner, ttl := r.String("owner"), r.Int("ttl")
		if err := r.Err(); err != nil {
			return err
		}
		_, d.ok = d.c.Acquire(owner, sec(ttl))
	case "renew":
		owner, token, ttl := r.String("rOwner"), r.Uint64("rToken"), r.Int("rTtl")
		if err := r.Err(); err != nil {
			return err
		}
		_, d.ok = d.c.Renew(owner, token, sec(ttl))
	case "release":
		owner, token := r.String("lOwner"), r.Uint64("lToken")
		if err := r.Err(); err != nil {
			return err
		}
		d.ok = d.c.Release(owner, token)
	case "write":
		token, value := r.Uint64("wToken"), r.Int("wValue")
		if err := r.Err(); err != nil {
			return err
		}
		d.ok = d.c.Write(token, value)
	case "tick":
		dt := r.Int("dt")
		if err := r.Err(); err != nil {
			return err
		}
		time.Sleep(sec(dt)) // virtual: the bubble clock jumps once every goroutine is blocked
		d.ok = true
	default:
		return fmt.Errorf("unknown action %q", action)
	}
	return nil
}

func (d *leaseDriver) Snapshot() leaseState {
	s := d.c.Snapshot()
	return leaseState{int64(time.Since(d.start) / time.Second), s.HasActive, s.ActiveOwner, s.ActiveToken,
		s.NextToken, s.StoreHasValue, s.StoreValue, s.StoreMaxToken, d.ok}
}

func (d *leaseDriver) Close() {}

// ---------------------------------------------------------------- C2 workqueue

type attemptView struct {
	ID     string `json:"id"`
	Status string `json:"status"`
}

type queueState struct {
	Attempts      []attemptView  `json:"attempts"`
	Queued        int            `json:"queued"`
	InFlight      []string       `json:"inFlight"`
	Accepted      []string       `json:"accepted"`
	Completed     map[string]int `json:"completed"`
	Closed        bool           `json:"closed"`
	CloseReturned bool           `json:"closeReturned"`
}

// queueObserved omits `queue` (channel contents; Go only exposes its length as `queued`).
var queueObserved = []string{"attempts", "queued", "inFlight", "accepted", "completed", "closed", "closeReturned"}

type attempt struct {
	id     string
	cancel context.CancelFunc
	status atomic.Value // string; written by the Submit goroutine
}

type queueDriver struct {
	variant       workqueue.Variant
	d             *workqueue.Dispatcher
	permits       map[string]chan struct{} // finishWorker releases a job blocked in process
	stop          chan struct{}            // teardown: release every blocked job
	stopOnce      sync.Once
	attempts      []*attempt
	closeReturned atomic.Bool
}

func (q *queueDriver) Reset(itf.Picks) error {
	q.permits = map[string]chan struct{}{}
	for _, id := range []string{"a", "b", "c", "d"} {
		q.permits[id] = make(chan struct{}, 2)
	}
	q.stop = make(chan struct{})
	q.d = workqueue.NewVariant(1, 1, func(_ context.Context, j workqueue.Job) error {
		select {
		case <-q.permits[j.ID]:
		case <-q.stop:
		}
		return nil
	}, q.variant)
	return nil
}

func (q *queueDriver) Step(action string, p itf.Picks) error {
	r := p.Reader()
	switch action {
	case "submit":
		id := r.String("sid")
		if err := r.Err(); err != nil {
			return err
		}
		ctx, cancel := context.WithCancel(context.Background())
		a := &attempt{id: id, cancel: cancel}
		a.status.Store("pending")
		q.attempts = append(q.attempts, a)
		go func() {
			var st string
			switch err := q.d.Submit(ctx, workqueue.Job{ID: id}); {
			case err == nil:
				st = "accepted"
			case errors.Is(err, context.Canceled):
				st = "canceled"
			case errors.Is(err, workqueue.ErrDuplicate):
				st = "duplicate"
			case errors.Is(err, workqueue.ErrClosed):
				st = "closed"
			default:
				st = "error: " + err.Error()
			}
			a.status.Store(st)
		}()
	case "cancelPending":
		i := r.Int("victim")
		if err := r.Err(); err != nil {
			return err
		}
		if i < 0 || i >= len(q.attempts) {
			return fmt.Errorf("victim %d out of range (%d attempts)", i, len(q.attempts))
		}
		q.attempts[i].cancel()
	case "finishWorker":
		id := r.String("fid")
		if err := r.Err(); err != nil {
			return err
		}
		select {
		case q.permits[id] <- struct{}{}:
		default:
			return fmt.Errorf("permit buffer for %q full", id)
		}
	case "closeStart":
		go func() {
			if err := q.d.Close(context.Background()); err == nil {
				q.closeReturned.Store(true)
			}
		}()
	default:
		return fmt.Errorf("unknown action %q", action)
	}
	return nil
}

func (q *queueDriver) Snapshot() queueState {
	s := q.d.Snapshot()
	views := make([]attemptView, len(q.attempts))
	for i, a := range q.attempts {
		views[i] = attemptView{a.id, a.status.Load().(string)}
	}
	var inFlight []string
	for _, id := range mbt.SortedKeys(s.InFlight) {
		for range s.InFlight[id] {
			inFlight = append(inFlight, id)
		}
	}
	if inFlight == nil {
		inFlight = []string{}
	}
	return queueState{views, s.Queued, inFlight, nonNil(mbt.SortedKeys(s.Accepted)), s.Completed,
		s.Closed, q.closeReturned.Load()}
}

func nonNil(s []string) []string {
	if s == nil {
		return []string{}
	}
	return s
}

// Close releases every blocked goroutine so the synctest bubble can exit even
// after a divergence: jobs are unblocked, Close drains/rejects the rest, and
// every Submit context is canceled.
func (q *queueDriver) Close() {
	if q.d == nil {
		return
	}
	q.stopOnce.Do(func() { close(q.stop) })
	_ = q.d.Close(context.Background())
	for _, a := range q.attempts {
		a.cancel()
	}
}
