package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const functionsFixture = "../../testdata/conformance/m94_functions"

// The model comes from a copy of the source without function values. Only this
// test compares that copy with the function that Go compiles, so it covers the
// order of calls, captured variables and copied receivers.
func TestFunctionValues(t *testing.T) {
	checkTexts(t, functionsFixture, "functions", "TestNativeFunctions", map[string]int{
		"Plain": 5, "Host": 25, "Last": 25, "Trimmed": 15, "First": 5,
		"Limit": 8, "Order": 8, "Shared": 8, "Late": 8, "Default": 8, "Listed": 40, "Valid": 40,
		"Copied": 24, "Twice": 18, "Weighted": 18, "Rebound": 8, "Filled": 8, "Sum": 3, "Highest": 3, "Nested": 3, "Passes": 3,
		"Counted": 8, "Hidden": 16, "Collected": 15, "Sentence": 25, "Again": 8, "Stepped": 15,
		"Has": 15, "Above": 15, "Even": 15, "Find": 15, "Pick": 15, "Shifted": 15,
		"Wrapped": 24, "Clamped": 24, "Discarded": 15, "Searched": 8, "Numbers": 8, "Kept": 8,
	})
}

func TestUnknownFunctionValues(t *testing.T) {
	for name, want := range map[string]string{
		"Total":     "a function literal changes total, which",
		"Mixed":     "Go does not order",
		"Chosen":    "depends on a branch or a loop",
		"Recursive": "a function variable that is assigned again",
		"Several":   "returned beside another result",
		"Outlived":  "is kept after the pass of a loop over functions that made it, and uses sum",
		"Unordered": "Go does not order a field read",
	} {
		if _, err := core.Load(functionsFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	// These have a model of a call to code from outside.
	for _, name := range []string{"Unknown", "Absent"} {
		if p, err := core.Load(functionsFixture, ".", name); err != nil || len(p.UnknownCalls()) != 1 {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// Two appends to one list can write the same place, so the second one can change
// what the first one returned.
func TestSecondAppendToFunctions(t *testing.T) {
	for _, name := range []string{"AppendTwice", "AppendInCall", "AppendInFields", "AppendToField", "AppendInLoop"} {
		if _, err := core.Load("../hunt/testdata/found", ".", name); err == nil {
			t.Errorf("%s has a model", name)
		}
	}
}
