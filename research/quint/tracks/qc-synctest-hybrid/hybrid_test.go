package hybrid

import (
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/research/quint/fixtures/lease"
	"github.com/nickethier/vergo/research/quint/fixtures/workqueue"
)

func TestLease(t *testing.T) {
	trace := generate[leaseState, leaseCommand](t, "lease.qnt", "step", 8)
	for _, tc := range []struct {
		name    string
		variant lease.Variant
		first   string
	}{
		{"Clean", lease.Clean, ""},
		{"MutantUnfencedWrite", lease.MutantUnfencedWrite, "staleWrite"},
		{"MutantZombieRenew", lease.MutantZombieRenew, "expiredRenew"},
		{"MutantBlindRelease", lease.MutantBlindRelease, "staleRelease"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			var diffs []difference[leaseState]
			start := time.Now()
			synctest.Test(t, func(t *testing.T) {
				d := newLeaseDriver(tc.variant)
				diffs = replay(t, trace, d.step, d.snapshot)
			})
			t.Logf("replay wall=%s", time.Since(start))
			check(t, diffs, tc.first)
		})
	}
}

func TestQueue(t *testing.T) {
	for _, sc := range []struct {
		name       string
		steps      int
		vulnerable workqueue.Variant
		first      string
	}{
		{"cancel", 5, workqueue.MutantCancelLeak, "cancel:c"},
		{"drain", 5, workqueue.MutantDropOnClose, "finish:a"},
		{"serial", 4, workqueue.Clean, ""},
		{"overlap", 9, workqueue.MutantDuplicateOnRetry, "retry:r"},
	} {
		t.Run(sc.name, func(t *testing.T) {
			trace := generate[queueState, noInput](t, "queue.qnt", sc.name, sc.steps)
			for _, tc := range []struct {
				name    string
				variant workqueue.Variant
			}{
				{"Clean", workqueue.Clean},
				{"MutantCancelLeak", workqueue.MutantCancelLeak},
				{"MutantDropOnClose", workqueue.MutantDropOnClose},
				{"MutantDuplicateOnRetry", workqueue.MutantDuplicateOnRetry},
			} {
				if tc.variant != workqueue.Clean && tc.variant != sc.vulnerable &&
					!(sc.name == "serial" && tc.variant == workqueue.MutantDuplicateOnRetry) {
					continue
				}
				t.Run(tc.name, func(t *testing.T) {
					var diffs []difference[queueState]
					start := time.Now()
					synctest.Test(t, func(t *testing.T) {
						d := newQueueDriver(tc.variant)
						defer d.shutdown()
						diffs = replay(t, trace, d.step, d.snapshot)
					})
					t.Logf("replay wall=%s", time.Since(start))
					first := ""
					if tc.variant == sc.vulnerable {
						first = sc.first
					}
					check(t, diffs, first)
					if sc.name == "overlap" && tc.variant == workqueue.MutantDuplicateOnRetry {
						last := diffs[len(diffs)-1]
						if last.Got.Completed != "abrr" {
							t.Fatalf("expected two completed executions of r, got %q", last.Got.Completed)
						}
					}
				})
			}
		})
	}
}

func check[S comparable](t *testing.T, diffs []difference[S], first string) {
	t.Helper()
	for _, d := range diffs {
		t.Logf("step=%d action=%s got=%+v want=%+v", d.Step, d.Action, d.Got, d.Want)
	}
	var got string
	if len(diffs) > 0 {
		got = diffs[0].Action
	}
	if got != first {
		t.Fatalf("first divergent action = %q, want %q", got, first)
	}
}
