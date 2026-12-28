package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/unmodeled"
)

// Compare compiled Go, the evaluator and both Lean definitions for structs with
// fields that have no model.
func TestUnmodeledFields(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	compareFunctions(t, "./testdata/unmodeled", map[string]any{
		"Listed": unmodeled.Listed, "Filtered": unmodeled.Filtered, "Pushed": unmodeled.Pushed, "Kept": unmodeled.Kept,
		"Served": unmodeled.Served, "Marked": unmodeled.Marked, "Boxed": unmodeled.Boxed, "Totalled": unmodeled.Totalled,
		"Watch": unmodeled.Watch,
	}, func(reflect.Type) any { return []int{-1, 1, 2} })
}

func TestUnmodeledFieldBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]string{
		"Server.Call": "", "Compares": "comparison of", "Contains": "comparison of", "Runs": "used in a way that Vergo does not follow",
		"Kids": "field Kids of type []", "Changed": "used in a way that Vergo does not follow", "Nil": "unsupported local storage",
	} {
		if _, err := core.Load("testdata/unmodeled", ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}
