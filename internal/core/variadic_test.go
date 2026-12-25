package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const variadicFixture = "../../testdata/conformance/m68_variadic"

// Compare functions with a ... parameter, and calls to them, with compiled Go.
func TestVariadic(t *testing.T) {
	compareNative(t, variadicFixture, "TestNativeVariadic", "variadic", map[string]shape{
		"Buffer": {5, true}, "Spread": {5, true}, "Sized": {9, true}, "Plain": {3, true},
		"Sum": {5, true}, "FirstSet": {5, true}, "Allowed": {10, true}, "Level.In": {3, true},
		"Total": {16, true}, "Name": {9, true}, "Within": {6, true}, "High": {3, true},
		"Rest": {6, false}, "Tail": {3, false},
	})
}

func TestVariadicRejections(t *testing.T) {
	for name, want := range map[string]string{
		"Build": "unsupported argument",
		"Count": "unsupported argument",
		"Lists": "unsupported argument",
		"Mixed": "unsupported local storage or address use: []any{...}",
		"Text":  "unsupported local storage or address use: []any{...}",
		"Clear": "writable function requires a leading integer slice argument",
	} {
		if _, err := core.Load(variadicFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got %v", name, err)
		}
	}
}
