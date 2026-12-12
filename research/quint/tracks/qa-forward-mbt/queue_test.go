package forward_test

import (
	"context"
	"errors"
	"fmt"
	"sync"
	"time"

	"github.com/nickethier/vergo/research/quint/fixtures/workqueue"
	"github.com/nickethier/vergo/research/quint/tracks/qa-forward-mbt/itf"
)

type queueDriver struct {
	variant     workqueue.Variant
	queue       *workqueue.Dispatcher
	held, allow chan struct{}
	unblock     sync.Once
	phase       int
	result      string
}

type queueState struct {
	Phase     int             `json:"phase"`
	Closed    bool            `json:"closed"`
	Accepted  map[string]bool `json:"accepted"`
	InFlight  map[string]int  `json:"inFlight"`
	Completed map[string]int  `json:"completed"`
	Queued    int             `json:"queued"`
	Result    string          `json:"result"`
}

func (d *queueDriver) Reset(itf.Picks) error {
	if err := d.cleanup(); err != nil {
		return err
	}
	*d = queueDriver{variant: d.variant, held: make(chan struct{}), allow: make(chan struct{}), result: "none"}
	held, allow := d.held, d.allow
	d.queue = workqueue.NewVariant(1, 1, func(_ context.Context, job workqueue.Job) error {
		if job.ID == "held" {
			close(held)
			<-allow
		}
		return nil
	}, d.variant)
	return nil
}

const queueLimit = 2 * time.Second

func (d *queueDriver) cleanup() error {
	if d.queue == nil {
		return nil
	}
	d.releaseWorker()
	return awaitQueue("cleanup", launch(func() error { return d.queue.Close(context.Background()) }))
}

func (d *queueDriver) releaseWorker() { d.unblock.Do(func() { close(d.allow) }) }

func (d *queueDriver) Step(action string, _ itf.Picks) error {
	var err error
	switch action {
	case "fill":
		err = d.fill()
	case "cancelSubmit":
		err = d.cancelSubmit()
	case "closeDrain":
		err = d.closeDrain()
	case "concurrentRetry":
		err = d.concurrentRetry()
	default:
		return fmt.Errorf("unknown queue action %q", action)
	}
	d.phase++
	return err
}

func (d *queueDriver) Snapshot() queueState {
	s := d.queue.Snapshot()
	return queueState{d.phase, s.Closed, s.Accepted, s.InFlight, s.Completed, s.Queued, d.result}
}

func (d *queueDriver) fill() error {
	ctx, cancel := context.WithTimeout(context.Background(), queueLimit)
	defer cancel()
	if err := awaitQueue("submit held", d.submit(ctx, "held")); err != nil {
		return err
	}
	select {
	case <-d.held:
	case <-ctx.Done():
		return fmt.Errorf("worker did not enter callback: %w", ctx.Err())
	}
	if err := awaitQueue("submit queued", d.submit(ctx, "queued")); err != nil {
		return err
	}
	d.result = "accepted"
	return nil
}

func (d *queueDriver) cancelSubmit() error {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	result := d.submit(ctx, "cancel")
	var err error
	select {
	case err = <-result:
	case <-time.After(100 * time.Millisecond):
		// A timeout alone could mean scheduling delay. Open space and check
		// the actual outcome: this request was canceled before submission.
		d.releaseWorker()
		err = awaitQueue("canceled submit after opening space", result)
	}
	switch {
	case errors.Is(err, context.Canceled):
		d.result = "canceled"
	case err == nil:
		d.result = "accepted"
	default:
		return fmt.Errorf("canceled submit: %w", err)
	}
	return d.cleanup()
}

func (d *queueDriver) closeDrain() error {
	ctx := observeDone()
	closed := launch(func() error { return d.queue.Close(ctx) })
	// Close evaluates Done after performing the close (and mutant cancellation).
	select {
	case <-ctx.checked:
		d.releaseWorker()
	case <-time.After(queueLimit):
		return fmt.Errorf("Close did not reach its wait")
	}
	if err := awaitQueue("close drain", closed); err != nil {
		return err
	}
	d.result = "closed"
	return nil
}

func (d *queueDriver) concurrentRetry() error {
	first := observeDone()
	a := d.submit(first, "retry")
	select {
	case <-first.checked:
	case <-time.After(queueLimit):
		return fmt.Errorf("first Submit did not reach its select")
	}
	second := observeDone()
	b := d.submit(second, "retry")
	// With a full buffer and a held worker, neither Submit can publish acceptance.
	// The clean duplicate returns early; the mutant evaluates Done in its select.
	var secondErr error
	var secondReturned bool
	select {
	case <-second.checked:
	case secondErr = <-b:
		secondReturned = true
	case <-time.After(queueLimit):
		return fmt.Errorf("second Submit neither returned nor reached its select")
	}
	d.releaseWorker()
	if err := awaitQueue("first retry", a); err != nil {
		return err
	}
	if !secondReturned {
		secondErr = awaitQueue("second retry", b)
	}
	switch {
	case errors.Is(secondErr, workqueue.ErrDuplicate):
		d.result = "accepted+duplicate"
	case secondErr == nil:
		d.result = "accepted+accepted"
	default:
		return secondErr
	}
	return d.cleanup() // Observe completions after a drain, not during worker scheduling.
}

func (d *queueDriver) submit(ctx context.Context, id string) <-chan error {
	return launch(func() error { return d.queue.Submit(ctx, workqueue.Job{ID: id}) })
}

func launch(fn func() error) <-chan error {
	result := make(chan error, 1)
	go func() { result <- fn() }()
	return result
}

func awaitQueue(operation string, result <-chan error) error {
	select {
	case err := <-result:
		return err
	case <-time.After(queueLimit):
		return fmt.Errorf("%s did not return before watchdog", operation)
	}
}

// observedContext exposes the caller's evaluation of a select operand. It
// preserves Background's cancellation semantics (Done returns nil).
type observedContext struct {
	context.Context
	checked chan struct{}
	once    sync.Once
}

func observeDone() *observedContext {
	return &observedContext{Context: context.Background(), checked: make(chan struct{})}
}

func (c *observedContext) Done() <-chan struct{} {
	c.once.Do(func() { close(c.checked) })
	return c.Context.Done()
}
