package hybrid

import (
	"context"
	"errors"
	"fmt"
	"sort"
	"strings"
	"testing/synctest"

	"github.com/nickethier/vergo/research/quint/fixtures/workqueue"
)

type queueState struct {
	Queued                                            itfInt
	Accepted, Active, Completed, Submits, CloseResult string
}

type attempt struct {
	cancel context.CancelFunc
	result byte
}

type queueDriver struct {
	dispatcher  *workqueue.Dispatcher
	permits     map[string]chan struct{}
	stopHolding chan struct{}
	attempts    []*attempt
	first       map[string]*attempt
	closeResult byte
}

func newQueueDriver(v workqueue.Variant) *queueDriver {
	d := &queueDriver{
		permits: make(map[string]chan struct{}), stopHolding: make(chan struct{}),
		first: make(map[string]*attempt), closeResult: '-',
	}
	for _, id := range []string{"a", "b", "c", "r"} {
		d.permits[id] = make(chan struct{}, 2) // Allow a second execution of r in the overlap control.
	}
	d.dispatcher = workqueue.NewVariant(1, 1, func(_ context.Context, job workqueue.Job) error {
		select {
		case <-d.permits[job.ID]:
		case <-d.stopHolding:
		}
		return nil
	}, v)
	return d
}

func (d *queueDriver) step(label string, _ noInput) error {
	kind, id, _ := strings.Cut(label, ":")
	if id != "" && d.permits[id] == nil {
		return fmt.Errorf("unknown job in %q", label)
	}
	switch kind {
	case "init":
	case "submit", "retry":
		if id == "" {
			return fmt.Errorf("missing submit job in %q", label)
		}
		ctx, cancel := context.WithCancel(context.Background())
		a := &attempt{cancel: cancel, result: 'p'}
		if _, exists := d.first[id]; !exists {
			d.first[id] = a
		}
		d.attempts = append(d.attempts, a)
		go func() {
			switch err := d.dispatcher.Submit(ctx, workqueue.Job{ID: id}); {
			case err == nil:
				a.result = 'o'
			case errors.Is(err, context.Canceled):
				a.result = 'c'
			case errors.Is(err, workqueue.ErrDuplicate):
				a.result = 'd'
			case errors.Is(err, workqueue.ErrClosed):
				a.result = 'x'
			default:
				a.result = '!'
			}
		}()
	case "cancel":
		if d.first[id] == nil {
			return fmt.Errorf("no submit to cancel for %q", id)
		}
		d.first[id].cancel()
	case "finish":
		select {
		case d.permits[id] <- struct{}{}:
		default:
			return fmt.Errorf("unused permit buffer full or unknown job %q", id)
		}
	case "close":
		if d.closeResult != '-' {
			return fmt.Errorf("close already started")
		}
		d.closeResult = 'p'
		go func() {
			if err := d.dispatcher.Close(context.Background()); err != nil {
				d.closeResult = '!'
			} else {
				d.closeResult = 'o'
			}
		}()
	default:
		return fmt.Errorf("unknown queue action %q", label)
	}
	return nil
}

func (d *queueDriver) snapshot() queueState {
	s := d.dispatcher.Snapshot()
	accepted := make(map[string]int, len(s.Accepted))
	for id, ok := range s.Accepted {
		if ok {
			accepted[id] = 1
		}
	}
	var submits strings.Builder
	for _, a := range d.attempts {
		submits.WriteByte(a.result) // All writes by Submit goroutines precede synctest.Wait.
	}
	closeResult := d.closeResult
	if s.Closed != (closeResult != '-') {
		closeResult = '!'
	}
	return queueState{itfInt(s.Queued), multiset(accepted), multiset(s.InFlight),
		multiset(s.Completed), submits.String(), string(closeResult)}
}

func multiset(counts map[string]int) string {
	ids := make([]string, 0, len(counts))
	for id, n := range counts {
		ids = append(ids, strings.Repeat(id, n))
	}
	sort.Strings(ids)
	return strings.Join(ids, "")
}

func (d *queueDriver) shutdown() {
	// Release the worker gates even on a divergence. Close also gives a stuck
	// cancel-ignoring Submit another way out without hiding the earlier diff.
	close(d.stopHolding)
	_ = d.dispatcher.Close(context.Background())
	synctest.Wait()
	for _, a := range d.attempts {
		a.cancel()
	}
}
