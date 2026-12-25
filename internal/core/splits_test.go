package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/splits"
)

// Compare compiled Go, the evaluator and both Lean definitions for functions
// that use a slice made by a function with a loop, such as strings.Split.
func TestSplits(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	functions := map[string]any{
		"Fields": splits.Fields, "Count": splits.Count, "First": splits.First, "Lines": splits.Lines, "Setting": splits.Setting,
		"Known": splits.Known, "Keys": splits.Keys, "Extended": splits.Extended, "Twice": splits.Twice, "Above": splits.Above, "Total": splits.Total, "Items": splits.Items,
	}
	compareFunctions(t, "./testdata/splits", functions, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[int]():
			return []int{-1, 0, 1, 3}
		case reflect.TypeFor[[]int]():
			return [][]int{nil, append(make([]int, 0, 8), 5, 6)}
		}
		return []string{"", ",", "x", "x,=", "k=v=w", ":a:\xff", "one\ntwo\n", "a, b,, , c"}
	})
}

// The memory rules hold for slices that a function with a loop returns.
func TestSplitBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]string{
		"Both": "two appends to one slice", "Lagging": "may have overwritten", "Behind": "may have overwritten",
		"Variable": "unsupported callee",
	} {
		if _, err := core.Load("../../testdata/conformance/m77_split", ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: %v, want %q", name, err, want)
		}
	}
}
