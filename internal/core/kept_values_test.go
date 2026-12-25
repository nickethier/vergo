package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const findFixture = "../../testdata/conformance/m85_find"

// A loop can keep and return structs and pointers.
func TestKeptValues(t *testing.T) {
	checkPointerValues(t, findFixture, "TestNativeShelf", "shelf", map[string]pointerShape{
		"Cheapest":    {pointerLoops, 9},
		"Combined":    {pointerLoops, 7},
		"Dearer":      {pointerLoops, 9},
		"Element":     {pointerLoops, 21},
		"Find":        {pointerLoops, 36},
		"Heaviest":    {pointerLoops, 7},
		"Latest":      {pointerLoops, 7},
		"Lightest":    {pointerLoops, 7},
		"Lookup":      {pointerLoops, 36},
		"PriceOf":     {pointerLoops, 36},
		"Raised":      {pointerLoops, 7},
		"Shelf.All":   {pointerPanics, 9},
		"Shelf.Below": {pointerLoops, 9},
		"Shelf.Get":   {pointerLoops, 36},
		"Shelf.Has":   {pointerLoops, 36},
		"Smallest":    {pointerLoops, 6},
	}, "Combined", "Heaviest")
}

func TestKeptValueUses(t *testing.T) {
	for name, want := range map[string]string{
		"Emptied":     "expected a direct collection access",
		"End":         "field Next of type",
		"Overwritten": "write to a list whose elements have pointers",
		"Raise":       "unsupported local storage",
		"Reused":      "store to a local variable after its address was used",
	} {
		if _, err := core.Load(findFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject serialized IR that follows a kept pointer without a test
// for nil, or that keeps a value without a model.
func TestKeptValueBoundary(t *testing.T) {
	for name, tc := range map[string]struct {
		want   string
		change func(*core.Program)
	}{
		"no test": {"a pointer is followed where it may be nil", func(p *core.Program) {
			n := p.Step
			for n.Cond.Op != "!" {
				n = n.Yes
			}
			*n = *n.No
		}},
		"unknown slot": {"invalid generic loop boundary", func(p *core.Program) { p.Slots[0] = "record:other" }},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, findFixture, ".", "Latest"))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}
