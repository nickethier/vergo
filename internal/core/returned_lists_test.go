package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// The hunt compares the models of the functions in this package with compiled
// Go. This test has the reasons for the others.
func TestReturnedListRejections(t *testing.T) {
	const (
		fixture = "../hunt/testdata/returned"
		second  = "a second append to the same list of functions, which can overwrite the element that the first one added"
		order   = "a call that returns a list of functions, in a statement that Vergo does not follow"
		changed = "a function is used in a way that Vergo does not follow"
	)
	for name, want := range map[string]string{
		"SecondAppend": second, "SecondAppendReturned": second, "SameTwice": second, "SameParameter": second, "GrowsTwice": second, "GrowsVariadic": second,
		"Order": order, "OrderCalls": order, "OrderPanic": order, "ShortCut": order, "Condition": order, "TwoRuns": order,
		"ChangedLater": changed, "ChangedName": changed, "Cut": changed,
		"ChangedResult": "a function that is returned is used in a way that Vergo does not follow",
		"Early":         "a function that returns a list of functions in more than one place",
		"Looped":        "a list or map of functions that grows in a loop",
		"Defers":        "a function literal uses a function variable that is assigned again",
		"Recursive":     "code that calls itself",
		"Beside":        "a function is returned beside another result",
	} {
		if _, err := core.Load(fixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	for _, name := range []string{"List", "Twice", "Both", "Counters", "Clone", "LabeledOrder", "Review", "Serve"} {
		if _, err := core.Load(fixture, ".", name); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
}
