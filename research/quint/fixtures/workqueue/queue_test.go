package workqueue

import (
	"context"
	"testing"
)

func TestCleanSubmitAndDrainClose(t *testing.T) {
	d := New(2, 1, func(ctx context.Context, j Job) error {
		return nil
	})
	ctx := context.Background()
	if err := d.Submit(ctx, Job{ID: "j1"}); err != nil {
		t.Fatalf("submit j1: %v", err)
	}
	if err := d.Submit(ctx, Job{ID: "j1"}); err != ErrDuplicate {
		t.Fatalf("expected ErrDuplicate, got %v", err)
	}
	if err := d.Submit(ctx, Job{ID: "j2"}); err != nil {
		t.Fatalf("submit j2: %v", err)
	}
	if err := d.Close(ctx); err != nil {
		t.Fatalf("close: %v", err)
	}
	if err := d.Submit(ctx, Job{ID: "j3"}); err != ErrClosed {
		t.Fatalf("expected ErrClosed after close, got %v", err)
	}
	st := d.Snapshot()
	if !st.Closed || st.Completed["j1"] != 1 || st.Completed["j2"] != 1 || len(st.InFlight) != 0 {
		t.Fatalf("unexpected final state: %+v", st)
	}
}
