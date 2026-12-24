package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const parsingFixture = "../../testdata/conformance/m82_parsing"

// Compare compiled functions that parse numbers and return errors of their own
// types with fresh and restored IR and both Lean definitions.
func TestErrorValues(t *testing.T) {
	checkTexts(t, parsingFixture, "parsing", "TestNativeParsing", map[string]int{
		"Port": 47, "Number": 47, "Signed": 47, "Small": 47, "Hex": 47, "Flag": 16, "Quantity": 47, "Digits": 47, "Total": 8,
		"Percent": 5, "Typed": 5, "Average": 10, "Admit": 20, "Tolerate": 40, "Wrapped": 20,
	})
}

func TestErrorValuesRejections(t *testing.T) {
	const harmless = " method of %s, which Vergo cannot show to be harmless"
	for name, want := range map[string]string{
		"Wraps":    strings.ReplaceAll(harmless, "%s", "*strconv.NumError"),
		"Based":    "the model of internal/strconv.ParseUint is too large for Lean to check",
		"Counts":   strings.ReplaceAll(harmless, "%s", "parsing.counting"),
		"Spins":    strings.ReplaceAll(harmless, "%s", "*parsing.spinning"),
		"Same":     "comparison of two errors",
		"Computed": "comparison of two errors",
		"Kept":     "unsupported local storage or address use",
		"Text":     "unresolved interface receiver",
		"Asserted": "expected a closed comma-ok assertion",
		"Is":       "unsupported callee: errors.Is",
	} {
		if _, err := core.Load(parsingFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got %v", name, err)
		}
	}
}
