package core_test

import (
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const genericFixture = "../../testdata/conformance/m101_generics"

// Compare compiled functions that use generic types and functions with fresh
// and restored IR and both Lean definitions.
func TestGenericCopies(t *testing.T) {
	const inputs = 8
	checkObservations(t, genericFixture, "TestNativeGenerics", "generics", map[string]observed{
		"Alike":   {"text", []string{"bool"}, inputs},
		"Between": {"text", []string{"text"}, inputs},
		"Copied":  {"text", []string{"int", "int"}, inputs},
		"Found":   {"text", []string{"bool"}, inputs},
		"Highest": {"text", []string{"text"}, inputs},
		"Kept":    {"text", []string{"int"}, inputs},
		"Least":   {"text", []string{"text"}, inputs},
		"Opened":  {"text", []string{"text"}, inputs},
		"Place":   {"text", []string{"int"}, inputs},
		"Popped":  {"text", []string{"text", "bool", "int"}, inputs},
		"Swapped": {"text", []string{"int", "text"}, inputs},
		"Wrapped": {"text", []string{"word"}, inputs},
		"Written": {"text", []string{"int", "int", "text"}, inputs},
	}, nil)
}

func TestGenericSelection(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for name, want := range map[string][]string{
		"Set.Has":                    {"uint64"},
		"Set[string].Has":            {"string"},
		"Set[Word].Has":              {"example.org/vergo/conformance/m101.Word"},
		"Total":                      {"int"},
		"Middle":                     {"uint64"},
		"Middle[string]":             {"string"},
		"Pair.Swap":                  {"uint64", "uint64"},
		"Pair[int,Set[string]].Swap": {"int", "example.org/vergo/conformance/m101.Set[string]"},
		"Page.Write":                 nil,
		"Named":                      nil,
	} {
		p, err := core.Load(genericFixture, ".", name)
		if err != nil {
			t.Errorf("%s: %v", name, err)
		} else if !slices.Equal(p.TypeArgs, want) {
			t.Errorf("%s: type arguments %v", name, p.TypeArgs)
		}
	}
	for _, name := range []string{"Set[[]int].Has", "Set[string,int].Has", "Total[string]", "Set[string].", "Set[string].Missing"} {
		if _, err := core.Load(genericFixture, ".", name); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
}

func TestGenericUses(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]string{
		"Absent":     "comparison of a slice with nil",
		"Concat":     "unsupported local storage",
		"Declared":   "unsupported local storage",
		"Keep":       "unsupported argument",
		"Tree.Depth": "field left",
		"Turned":     "slices.Reverse",
	} {
		if _, err := core.Load(genericFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}
