package qb_test

import (
	"fmt"
	"runtime"
	"sync/atomic"
	"testing"

	"github.com/nickethier/vergo/research/quint/fixtures/transfer"
	"github.com/nickethier/vergo/research/quint/tracks/qb-trace-validation/traceval"
)

func TestTransfer(t *testing.T) {
	for _, tc := range []struct {
		name    string
		variant transfer.Variant
		valid   bool
	}{
		{"Clean", transfer.Clean, true},
		{"MutantLockGapTOCTOU", transfer.MutantLockGapTOCTOU, false},
		{"MutantDoubleCommit", transfer.MutantDoubleCommit, false},
		{"MutantOverflowKernel", transfer.MutantOverflowKernel, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(4))
			tr := new(traceval.Trace)
			var ledger *transfer.Ledger
			reset := func(a, b uint64) {
				ledger = transfer.NewVariant(a, b, tc.variant)
				tr.Observe("Reset", transfer.State{Pool: transfer.Pool{A: a, B: b}})
			}
			reserve := func(id string, n uint64, raced *atomic.Int32) func() string {
				return func() string {
					ok := ledger.Reserve(id, n)
					if ok && raced != nil {
						raced.Add(1)
					}
					return traceval.Event("Reserve", id, n, ok)
				}
			}
			commit := func(id string) func() string {
				return func() string { return traceval.Event("Commit", id, ledger.Commit(id)) }
			}
			snapshot := func() { tr.Observe("Snapshot", ledger.Snapshot()) }

			// Two reservations race for a single unit. Linearizable outcomes:
			// exactly one succeeds. The mutant lets both through.
			overbooked := 0
			for range rounds {
				reset(1, 0)
				var granted atomic.Int32
				tr.Concurrently(reserve("a", 1, &granted), reserve("b", 1, &granted))
				snapshot()
				if granted.Load() == 2 {
					overbooked++
				}
			}
			// Idempotent duplicate reserve racing with itself, then racing commits.
			for range rounds {
				reset(4, 0)
				tr.Concurrently(reserve("a", 2, nil), reserve("a", 2, nil))
				tr.Concurrently(commit("a"), commit("a"))
				snapshot()
			}
			// Commit/Abort race on one reservation.
			for range rounds {
				reset(4, 0)
				tr.Do(reserve("a", 2, nil))
				tr.Concurrently(commit("a"), func() string {
					return traceval.Event("Abort", "a", ledger.Abort("a"))
				})
				snapshot()
			}
			// Destination overflow: B is already at uint64 max.
			reset(1, ^uint64(0))
			tr.Do(reserve("a", 1, nil))
			tr.Do(commit("a"))
			snapshot()

			t.Logf("race witness: both racing reservations succeeded in %d/%d rounds", overbooked, rounds)
			expect(t, tr, "transfer", tc.valid)
		})
	}
}

// TestTransferSchedulerSensitivity checks that the Quint verdict agrees with a
// direct Go-side oracle (both racing reservations granted a single unit) for
// the TOCTOU mutant at several GOMAXPROCS settings.
func TestTransferSchedulerSensitivity(t *testing.T) {
	for _, procs := range []int{1, 2, 8} {
		t.Run(fmt.Sprintf("GOMAXPROCS=%d", procs), func(t *testing.T) {
			defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(procs))
			tr := new(traceval.Trace)
			overbooked := 0
			for range 16 {
				l := transfer.NewVariant(1, 0, transfer.MutantLockGapTOCTOU)
				tr.Observe("Reset", transfer.State{Pool: transfer.Pool{A: 1}})
				var granted atomic.Int32
				reserve := func(id string) func() string {
					return func() string {
						ok := l.Reserve(id, 1)
						if ok {
							granted.Add(1)
						}
						return traceval.Event("Reserve", id, uint64(1), ok)
					}
				}
				tr.Concurrently(reserve("a"), reserve("b"))
				tr.Observe("Snapshot", l.Snapshot())
				if granted.Load() == 2 {
					overbooked++
				}
			}
			t.Logf("oracle: overbooked in %d/16 rounds", overbooked)
			expect(t, tr, "transfer", overbooked == 0)
		})
	}
}
