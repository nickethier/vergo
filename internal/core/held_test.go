package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/held"
)

// Compare compiled Go, the evaluator and both Lean definitions for methods that
// change elements of a slice that a struct holds.
func TestHeldSlices(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	compareFunctions(t, "./testdata/held", map[string]any{
		"Added": held.Added, "Swapped": held.Swapped, "Filled": held.Filled, "Tagged": held.Tagged, "AtMost": held.AtMost,
		"Marked": held.Marked, "Pushed": held.Pushed, "First": held.First, "Rest": held.Rest, "Running": held.Running, "Reversed": held.Reversed,
		"Until": held.Until, "Apart": held.Apart, "Either": held.Either, "Tally": held.Tally,
		"Copied": held.Copied, "Shifted": held.Shifted, "Passed": held.Passed, "Bound": held.Bound,
	}, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[uint64]():
			return []uint64{0, 1, 63, 128, 200}
		case reflect.TypeFor[string]():
			return []string{"", "x"}
		case reflect.TypeFor[[]int]():
			return [][]int{nil, {3}, {1, 5, -1, 2}}
		}
		return []int{-1, 0, 1, 2, 3, 7}
	})
}

// Go shows a write to every slice with the same memory. The model has one list
// for each slice, so another slice must not read these elements.
func TestHeldSliceBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	const suite = "../../testdata/conformance/m95_held"
	for name, reason := range map[string]string{
		"Shared":       "may have overwritten",
		"Snapshot":     "may have overwritten",
		"Tail":         "may have overwritten",
		"Returned":     "something else may reach",
		"Twice":        "may have overwritten",
		"Through":      "may have overwritten",
		"Address":      "a store may have overwritten",
		"Caller":       "something else may reach",
		"Value":        "something else may reach",
		"Set.Replaced": "after its slice was replaced",
		"Set.Grown":    "after its slice was replaced",
		"Set.Boxed":    "unsupported local storage or address use",
		"Bound":        "may have overwritten",
	} {
		if _, err := core.Load(suite, ".", name); err == nil || !strings.Contains(err.Error(), reason) {
			t.Errorf("%s: %v", name, err)
		}
	}
	writes := "append.example.org/vergo/conformance/m95.Set.Add.arg0.words"
	got := core.ModelAssumptions([]*core.Program{evalLoad(t, suite, ".", "Set.Add")})
	if !strings.Contains(got[writes], "No other slice may use its memory") {
		t.Errorf("assumptions %v", got)
	}
}
