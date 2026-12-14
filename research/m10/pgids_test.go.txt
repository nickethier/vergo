package common

import (
	"slices"
	"testing"
)

func TestVergoPgidsBaseline(t *testing.T) {
	maxInt := int(^uint(0) >> 1)
	for _, input := range []Pgids{nil, {}, {7}, {7, 7}, {0, 1 << 63, ^Pgid(0), 3}} {
		// Use an interior view so writes outside the frame are observable.
		backing := append(append(Pgids{41}, input...), 43)
		ids := backing[1 : len(backing)-1]
		if input == nil {
			ids = nil
		}
		before := slices.Clone(backing)
		if ids.Len() != len(input) {
			t.Fatalf("Len mismatch for %v", input)
		}
		indices := []int{-maxInt - 1, -1, len(ids), maxInt}
		for i := range ids {
			indices = append(indices, i)
		}
		for _, i := range indices {
			for _, j := range indices {
				valid := i >= 0 && i < len(ids) && j >= 0 && j < len(ids)
				var less bool
				if vergoPgidsPanicked(func() { less = ids.Less(i, j) }) != !valid ||
					valid && less != (input[i] < input[j]) || !slices.Equal(backing, before) {
					t.Fatalf("Less mismatch for %v at %d,%d", input, i, j)
				}
				want := slices.Clone(before)
				if valid {
					want[i+1] = input[j]
					want[j+1] = input[i]
				}
				if vergoPgidsPanicked(func() { ids.Swap(i, j) }) != !valid || !slices.Equal(backing, want) {
					t.Fatalf("Swap mismatch for %v at %d,%d: got %v want %v", input, i, j, backing, want)
				}
				copy(backing, before)
			}
		}
	}
}

func vergoPgidsPanicked(f func()) (p bool) {
	defer func() { p = recover() != nil }()
	f()
	return false
}
