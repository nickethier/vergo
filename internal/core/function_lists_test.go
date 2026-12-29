package core_test

import (
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const registriesFixture = "../hunt/testdata/registries"

// The hunt compares the models of the functions in that package with compiled Go.
// This test has the reasons for the others.
func TestFunctionListRejections(t *testing.T) {
	const second = "a second append to the same list of functions, which can overwrite the element that the first one added"
	for name, want := range map[string]string{
		"Overwritten": second, "OverwrittenInside": second, "OverwrittenMaybe": second, "ParameterRoom": second,
		"Grows":      "a list or map of functions that grows in a loop",
		"PipeOrder":  "a call that changes a struct with functions, in a statement that Vergo does not follow",
		"PipeBranch": "a call that changes a struct with functions, in a statement that Vergo does not follow",
	} {
		if _, err := core.Load(registriesFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	const fixture = "../../testdata/conformance/m127_functions"
	for name, want := range map[string]string{
		"Renamed": "a write to a map of functions that may have a second name",
		"Changed": "package variable changed with functions can change: Install can change it",
	} {
		if _, err := core.Load(fixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// A model that takes functions from a package variable says so.
func TestFunctionTableAssumption(t *testing.T) {
	const fixture = "../../testdata/conformance/m127_functions"
	for name, want := range map[string]string{"Judge": "rules", "Unit": "units", "Missing": "units", "Fee": ""} {
		p, err := core.Load(fixture, ".", name)
		if err != nil {
			t.Fatal(err)
		}
		has := slices.ContainsFunc(p.Variables, func(v string) bool { return strings.HasSuffix(v, "."+want) })
		if want == "" && len(p.Variables) != 0 || want != "" && !has {
			t.Errorf("%s: package variables %q, want %q", name, p.Variables, want)
		}
	}
}
