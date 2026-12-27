package mbt

import (
	"errors"
	"slices"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
)

func TestShorterPlans(t *testing.T) {
	for _, n := range []int{2, 3, 8, 20, 60} {
		var plans [][]int
		for size := n - 1; size > 0; size /= 2 {
			plans = append(plans, shorterPlans(n, size)...)
		}
		for _, p := range plans {
			if len(p) >= n || p[len(p)-1] != n-1 || !slices.IsSorted(p) {
				t.Fatalf("%d steps: bad plan %v", n, p)
			}
		}
		has := func(want []int) bool {
			return slices.ContainsFunc(plans, func(p []int) bool { return slices.Equal(p, want) })
		}
		all := make([]int, n)
		for i := range all {
			all[i] = i
		}
		if !has([]int{n - 1}) {
			t.Fatalf("%d steps: no plan has only the last step", n)
		}
		for i := range n - 1 {
			if !has(slices.Delete(slices.Clone(all), i, i+1)) {
				t.Fatalf("%d steps: no plan leaves out only step %d", n, i)
			}
		}
		if len(plans) > 300 {
			t.Fatalf("%d steps: %d plans", n, len(plans))
		}
	}
	if plans := shorterPlans(8, 1); !slices.ContainsFunc(plans, func(p []int) bool { return slices.Equal(p, []int{0, 2, 3, 4, 6, 7}) }) {
		t.Fatal("no plan leaves out a pair of steps that are apart")
	}
}

func TestSameFailure(t *testing.T) {
	differs := func(action string, paths ...string) TraceResult {
		m := &Mismatch{Action: action}
		for _, p := range paths {
			m.Diffs = append(m.Diffs, itf.FieldDiff{Path: p})
		}
		return TraceResult{Mismatch: m}
	}
	fails := func(action, phase, text string) TraceResult {
		return TraceResult{DriverErr: &DriverFailure{Action: action, Phase: phase, Err: errors.New(text)}}
	}
	for _, tc := range []struct {
		name string
		a, b TraceResult
		want bool
	}{
		{"other element", differs("pay", "conns[1].open", "charges"), differs("pay", "charges", "conns[2].toServer[0]"), true},
		{"other variable", differs("pay", "charges"), differs("pay", "paid"), false},
		{"other action", differs("pay", "charges"), differs("retry", "charges"), false},
		{"other number", fails("pay", "panic", "index 3 out of range"), fails("pay", "panic", "index 12 out of range"), true},
		{"other error", fails("pay", "step", "closed"), fails("pay", "step", "timeout"), false},
		{"other phase", fails("pay", "step", "closed"), fails("pay", "close", "closed"), false},
		{"other kind", differs("pay", "charges"), fails("pay", "step", "closed"), false},
		{"pass", TraceResult{}, TraceResult{}, false},
	} {
		if got := sameFailure(tc.a, tc.b); got != tc.want {
			t.Errorf("%s: got %v", tc.name, got)
		}
	}
}
