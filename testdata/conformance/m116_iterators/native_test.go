package loops

import (
	"maps"
	"slices"
	"testing"
)

// TestIterators pins what Go does in the functions of this package, also where
// Vergo refuses them.
func TestIterators(t *testing.T) {
	check := func(name string, got, want any) {
		t.Helper()
		if got != want {
			t.Errorf("%s: got %v, want %v", name, got, want)
		}
	}
	check("EmptyPart", EmptyPart("a..b") && EmptyPart("") && !EmptyPart("a.b"), true)
	check("Sum", Sum([]int{1, 2}, []int{3}), 9)
	check("Moved", Moved([]int{1, 1, 1}), 27)
	check("Resumed", Resumed(6), 9210)
	check("Odd", slices.Equal(Odd(6), []int{5, 3, 1}), true)
	check("Tickets", Tickets(1), 231)
	check("Fees", Fees(2, 3), 6-2+4+3*5)
	check("Tags", maps.Equal(Tags("a", ""), map[string]string{"app": "a"}), true)
	check("Repeated", Repeated([]int{1, 2, 1}) && !Repeated([]int{1, 2}), true)
	check("Weighed", Weighed([]int{4, 4, 7, 5, 5}), 18)
	check("Finished", Finished(3), true) // The iterator runs on after the break.
	check("Swapped", Swapped(3), 3)
}

// The rejected loops do not always give the same answer.
func TestOrder(t *testing.T) {
	first, stopped := map[int]bool{}, map[int]bool{}
	panics, returns := false, false
	for range 1000 {
		first[First([]int{1, 2, 3})], stopped[Stopped([]int{1, 2, 3})] = true, true
		func() {
			defer func() {
				if recover() != nil {
					panics = true
				}
			}()
			returns = Inverse([]int{0, 5, 5}) || returns
		}()
	}
	if len(first) != 3 || len(stopped) < 3 || !panics || !returns {
		t.Error("every loop has the same order")
	}
}
