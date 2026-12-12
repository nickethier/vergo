package search

// LowerBound returns the first index whose value is at least key, or len(xs).
// The input must be sorted in nondecreasing order and stable during the call.
func LowerBound(xs []uint64, key uint64) int {
	lo, hi := 0, len(xs)
	for lo < hi {
		m := lo + (hi-lo)/2
		if xs[m] < key {
			lo = m + 1
		} else {
			hi = m
		}
	}
	return lo
}
