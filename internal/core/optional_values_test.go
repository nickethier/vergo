package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const optionalFixture = "../../testdata/conformance/m84_optional"

// Numbers, strings and Booleans behind pointers follow the rules of structs.
func TestOptionalValues(t *testing.T) {
	checkPointerValues(t, optionalFixture, "TestNativeSettings", "settings", map[string]pointerShape{
		"Clamp":               {pointerTotal, 180},
		"Copied":              {pointerTotal, 6},
		"Default":             {pointerPanics, 6},
		"Delay":               {pointerTotal, 4},
		"Doubled":             {pointerTotal, 5},
		"Filled":              {pointerTotal, 5},
		"High":                {pointerTotal, 6},
		"Level.High":          {pointerTotal, 6},
		"Limit":               {pointerPanics, 5},
		"Merge":               {pointerTotal, 16},
		"Must":                {pointerPanics, 6},
		"Of":                  {pointerTotal, 5},
		"Parsed":              {pointerPanics, 5},
		"Repeated":            {pointerLoops, 30},
		"Settings.GetRetries": {pointerTotal, 5},
		"Settings.LimitRef":   {pointerPanics, 5},
		"Strict":              {pointerTotal, 4},
		"Sum":                 {pointerLoops, 7},
		"Title":               {pointerTotal, 4},
		"Zero":                {pointerTotal, 1},
	})
}

func TestOptionalValueUses(t *testing.T) {
	for name, want := range map[string]string{
		"Head":       "expected a direct collection access",
		"Row":        "unsupported argument *[2]int64",
		"Same":       "comparison of two pointers",
		"Save":       "kept = p",
		"Set":        "unsupported local storage",
		"Smallest":   "unsupported live value at loop header",
		"Stale":      "store to a local variable after its address was used",
		"StaleField": "unsupported local storage",
		"Swap":       "unsupported local storage",
		"Twice":      "unsupported argument **int64",
	} {
		if _, err := core.Load(optionalFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject serialized IR that reads an optional number without a
// test for nil, or that gives its pointer another type.
func TestOptionalValueBoundary(t *testing.T) {
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"no panic": {"Must", "a pointer is followed where it may be nil", func(p *core.Program) { *p.Entry = *p.Entry.Yes }},
		"other bound": {"Clamp", "a pointer is followed where it may be nil", func(p *core.Program) {
			p.Entry.Cond.Args[0].ID = 1
		}},
		"other key": {"Must", "invalid pointer record", func(p *core.Program) {
			p.Records["record:*uint64"] = p.Records["record:*int64"]
		}},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, optionalFixture, ".", tc.load))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}
