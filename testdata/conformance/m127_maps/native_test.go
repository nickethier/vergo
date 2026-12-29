package stocks

import "testing"

// TestLedgers pins what Go does in the functions of this package, also where
// Vergo refuses them.
func TestLedgers(t *testing.T) {
	check := func(name string, got, want any) {
		t.Helper()
		if got != want {
			t.Errorf("%s: got %v, want %v", name, got, want)
		}
	}
	type pair struct{ a, b int }
	two := func(a, b int) pair { return pair{a, b} }
	check("Stock", two(Stock(true, 4)), pair{5, 1})
	check("Stock", two(Stock(false, 4)), pair{4, 2})
	left, count, there := Dropped("a", 4)
	check("Dropped", left == 0 && count == 0 && there, true)
	left, count, there = Dropped("b", 4)
	check("Dropped", left == 0 && count == 4 && there, true)
	check("History", two(History("x", 4)), pair{3, 6})
	check("History", two(History("y", 4)), pair{2, 5})
	check("Kind", Kind(false, 9), 9)
	check("Kind", Kind(true, 9), -4)
	check("Unmade", Unmade(true), 1)
	check("Unmade", func() (yes bool) {
		defer func() { yes = recover() != nil }()
		Unmade(false)
		return false
	}(), true)

	// Two names of one map or list see the same changes.
	check("SharedRow", SharedRow(5), 5)
	check("Copied", Copied(5), 5)
	check("Kept", Kept(5), 5)
	check("Forked", Forked(5), 6)
}
