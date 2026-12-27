package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// The packages iterators, functions and orders of internal/hunt/testdata compare
// the models of such code with compiled Go. These functions have no model.
func TestIteratorRejections(t *testing.T) {
	const order, yield = "range over a map that is not a parameter", "an iterator that calls yield in a way that Vergo does not follow"
	t.Setenv("GOWORK", "off")
	for dir, functions := range map[string]map[string]string{
		"../../testdata/conformance/m116_iterators": {
			"Finished": yield, "Every": "a loop over an iterator that Vergo does not know", "First": order, "Stopped": order, "Inverse": order,
			"Swapped": "field Of of type func(int) int is not modeled",
		},
		"../hunt/testdata/iterators": {"Forever": yield, "Goto": "goto beside function values", "Cleanup": yield},
		"../hunt/testdata/orders": {
			"First": order, "Div": order, "Two": order, "SumBreak": order, "Reads": order, "Reset": order,
		},
	} {
		for name, want := range functions {
			if _, err := core.Load(dir, ".", name); err == nil || !strings.Contains(err.Error(), want) {
				t.Errorf("%s %s: want %q, got %v", dir, name, want, err)
			}
		}
	}
}

// The error names the call of yield, which is what the user can change.
func TestIteratorLine(t *testing.T) {
	t.Setenv("GOWORK", "off")
	_, err := core.Load("../../testdata/conformance/m116_iterators", ".", "Finished")
	if err == nil || !strings.HasPrefix(err.Error(), "rejected.go:8:") {
		t.Errorf("got %v", err)
	}
}
