package main

import (
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestReadPins(t *testing.T) {
	pins, err := readPins("../../" + pinFile)
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range pins {
		if m.About == "" || !strings.HasPrefix(m.Version, "v") {
			t.Errorf("incomplete pin %+v", m)
		}
	}
}

func TestUnlockEstimates(t *testing.T) {
	function := func(fixes ...core.Fix) blockedFunction {
		return blockedFunction{module: "m", fixes: set(fixes...)}
	}
	functions := []blockedFunction{
		function("a"),
		function("b", "c"), function("b", "c"), function("b", "c"),
		function("a", "d"),
		function(core.FixUnselectable), function(core.FixUntagged),
	}
	if n := unlocked(functions, set("a", "b")); n != 1 {
		t.Errorf("a and b unlock %d functions, want 1", n)
	}
	// Neither b nor c unlocks anything alone, but together they beat a.
	steps := greedy(functions, 10)
	var order []core.Fix
	for _, s := range steps {
		order = append(order, s.fixes...)
	}
	if !slices.Equal(order, []core.Fix{"b", "c", "a", "d"}) || steps[len(steps)-1].total != 5 {
		t.Errorf("unexpected order %+v", steps)
	}
	page := render([]moduleResult{{module: module{Path: "m", Version: "v1.0.0"}, accepted: 1, blocked: functions}}, "go1.0")
	if !strings.Contains(page, "accepts 1 of 8 functions (12.5%)") {
		t.Errorf("unexpected report:\n%s", page)
	}
}
