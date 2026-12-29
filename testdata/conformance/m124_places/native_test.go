package places

import (
	"bytes"
	"slices"
	"testing"
)

// TestPlaces pins what Go does in the functions of this package, also where
// Vergo refuses them.
func TestPlaces(t *testing.T) {
	check := func(name string, got, want any) {
		t.Helper()
		if got != want {
			t.Errorf("%s: got %v, want %v", name, got, want)
		}
	}
	groups, longest := Grouped([]int{1, 2, 11, 21, 12})
	check("Grouped", [2]int{groups, longest}, [2]int{2, 3})
	check("Kept", slices.Equal(Kept([]int{1, 0, 2, -1}), []int{1, 2}), true)
	check("Masked", Masked("a.b.c")+Masked(""), "*.b.c*")
	check("Framed", bytes.Equal(Framed(7, []byte{1, 2, 3}), []byte{7, 3, 1, 2, 3}), true)
	check("Most", Most([]int{1, 2, 2, 5}), 2)
	units, ok := Units(9, 4)
	check("Units", ok && units == 4, true)

	spare := make([]int, 1, 4)
	check("Forked", Forked(spare, 1, 2), 2)                                            // The second append overwrote the 1.
	check("Forked", Forked([]int{0}, 1, 2), 1)                                         // Each append made a new array.
	check("Stale", Stale([]int{0, 1, 2}), 2*1000+1*100+2*10+2)                         // The list is 1, 2, 2 now.
	check("Ahead", slices.Equal(Ahead([]int{1, 2, 3}), []int{1, 1, 1, 1, 3, 3}), true) // The 2 was overwritten.
	check("Lost", slices.Equal(Lost([]row{{vals: []int{5}}, {}}, 1), []int{5, 3}), true)
	check("Inner", Inner(8), 8)
}
