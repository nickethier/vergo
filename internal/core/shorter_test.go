package core_test

import (
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/shorter"
)

// Compare compiled Go, the evaluator and both Lean definitions for functions
// that keep the first elements of a slice and append after them. The slices are
// new for each call, because these functions write over their elements. They
// have no spare capacity, so Go panics where the model does.
func TestShorterSlices(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	functions := map[string]any{
		"Replaced": func(s shorter.Stack, n int) (shorter.Stack, int) {
			s.Items = slices.Clip(slices.Clone(s.Items))
			return shorter.Replaced(s, n)
		},
		"Emptied": func(s shorter.Stack, n int) shorter.Stack {
			s.Items = slices.Clip(slices.Clone(s.Items))
			return shorter.Emptied(s, n)
		},
		"Removed":    func(xs []int, i int) []int { return shorter.Removed(slices.Clip(slices.Clone(xs)), i) },
		"Restarted":  func(xs []int, n int) []int { return shorter.Restarted(slices.Clip(slices.Clone(xs)), n) },
		"Before":     func(xs []int, n int) (int, []int) { return shorter.Before(slices.Clip(slices.Clone(xs)), n) },
		"LastOf":     func(xs []int, n int) []int { return shorter.LastOf(slices.Clip(slices.Clone(xs)), n) },
		"Calculated": shorter.Calculated, "Balanced": shorter.Balanced, "Page": shorter.Page, "RemovedCopy": shorter.RemovedCopy,
		"Clipped": shorter.Clipped, "WithoutLast": shorter.WithoutLast, "Middle": shorter.Middle,
	}
	compareFunctions(t, "./testdata/shorter", functions, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[int]():
			return []int{-1, 0, 1, 3}
		case reflect.TypeFor[string]():
			return []string{"", "([])", "(]", "a[(b)", ")"}
		case reflect.TypeFor[[]int]():
			return [][]int{nil, {7}, {4, 5, 6}}
		case reflect.TypeFor[[]string]():
			return [][]string{nil, {"", ""}, slices.Clip([]string{"a", "", "b", ""})}
		}
		return []shorter.Stack{{}, {Items: []int{3}, Peak: 2}, {Items: []int{1, 2, 3}, Peak: 3}}
	})
}

// An append after a shorter slice writes over elements that something else may
// read later.
func TestShorterSliceBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	const suite = "../../testdata/conformance/m76_shorter"
	for _, name := range []string{"Filter", "Original", "Snapshot", "Head", "Rest", "Tail", "Lagging", "Behind", "Overlap", "Through", "Fields", "Literal", "Kept"} {
		if _, err := core.Load(suite, ".", name); err == nil || !strings.Contains(err.Error(), "may have overwritten") {
			t.Errorf("%s: %v", name, err)
		}
	}
	for name, want := range map[string]map[string]string{
		"Stack.Push": {"append.example.org/vergo/conformance/m76.Stack.Push.arg0.Items": "between its length and its capacity"},
		"Stack.Pop":  {},
		"Remove": {
			"append.example.org/vergo/conformance/m76.Remove.arg0":  "which overwrites its elements",
			"slice_bounds.example.org/vergo/conformance/m76.Remove": "Go allows n up to the capacity",
		},
	} {
		got := core.ModelAssumptions([]*core.Program{evalLoad(t, suite, ".", name)})
		for key, text := range got {
			if strings.HasPrefix(key, "append.") || strings.HasPrefix(key, "slice_bounds.") {
				if want[key] == "" || !strings.Contains(text, want[key]) {
					t.Errorf("%s: unexpected assumption %s: %s", name, key, text)
				}
				delete(want, key)
			}
		}
		if len(want) != 0 {
			t.Errorf("%s: missing assumptions %v", name, want)
		}
	}
}
