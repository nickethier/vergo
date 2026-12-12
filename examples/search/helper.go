package search

// Midpoint assumes 0 <= lo <= hi.
func Midpoint(lo, hi int) int {
	return lo + (hi-lo)/2
}

// LowerBoundHelper has the same contract as LowerBound. Its proof consumes
// the midpoint lemma checked against the extracted helper.
func LowerBoundHelper(xs []uint64, key uint64) int {
	lo, hi := 0, len(xs)
	for lo < hi {
		m := Midpoint(lo, hi)
		if xs[m] < key {
			lo = m + 1
		} else {
			hi = m
		}
	}
	return lo
}
