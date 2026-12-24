package core_test

import "testing"

// Compare compiled functions that call several loops, or call loops inside
// their own.
func TestOwnFuel(t *testing.T) {
	checkTexts(t, "../../testdata/conformance/m70_versions", "versions", "TestNativeVersions", map[string]int{
		"Release": 11, "Letters": 7, "Total": 28, "Later": 14, "Share": 63, "Halves": 12, "Newer": 36, "Most": 24, "Folder": 6,
		"Same": 25, "Within": 25, "Mutual": 25, "Level": 25,
	})
}
