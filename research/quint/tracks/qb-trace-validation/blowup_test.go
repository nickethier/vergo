package qb_test

import (
	"fmt"
	"testing"

	"github.com/nickethier/vergo/research/quint/tracks/qb-trace-validation/traceval"
)

// TestSearchBlowup is the synthetic worst case for the linearizability search:
// n fully overlapping writes that all legally succeed in any order, so the
// number of (state, done-set) configurations is 2^n. Real goroutine traces
// overlap far less (see TestLeaseSearchGrowth); this bounds what a very
// contended trace can cost.
func TestSearchBlowup(t *testing.T) {
	for _, n := range []int{6, 9, 12} {
		t.Run(fmt.Sprintf("%doverlapping", n), func(t *testing.T) {
			tr := new(traceval.Trace)
			tr.Observe("Reset")
			ends := make([]func(...string), n)
			for i := range ends {
				ends[i] = tr.Begin()
			}
			for i, end := range ends {
				end(traceval.Event("Write", 1, i, true))
			}
			expect(t, tr, "lease", true)
		})
	}
}
