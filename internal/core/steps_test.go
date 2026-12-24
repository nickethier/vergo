package core_test

import "testing"

// Compare compiled loops that call functions which can panic, or which return
// strings and several results.
func TestSteps(t *testing.T) {
	checkTexts(t, "../../testdata/conformance/m62_steps", "steps", "TestNativeSteps", map[string]int{
		"Divisions": 20, "LastField": 10, "Repeats": 40, "Slope": 50, "Unwrap": 100, "Quoted": 12, "Costs": 36,
	})
}
