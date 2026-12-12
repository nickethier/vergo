// Package search provides independent loop shapes and deliberate defects.
package search

// Third uses a different split ratio, reversed condition, and swapped branch order.
func Third(values []uint64, needle uint64) int {
	stop, start := len(values), 0
	for stop > start {
		pivot := start + (stop-start)/3
		if needle <= values[pivot] {
			stop = pivot
		} else {
			start = pivot + 1
		}
	}
	return start
}

// UpperBound deliberately handles ties differently.
func UpperBound(items []uint64, target uint64) int {
	left, right := 0, len(items)
	for left < right {
		at := left + (right-left)/2
		if items[at] <= target {
			left = at + 1
		} else {
			right = at
		}
	}
	return left
}

// Stalled can loop forever. Never execute with native Go.
func Stalled(xs []uint64, key uint64) int {
	lo, hi := 0, len(xs)
	for lo < hi {
		m := lo + (hi-lo)/2
		if xs[m] < key {
			lo = m
		} else {
			hi = m
		}
	}
	return lo
}

func PastEnd(xs []uint64, key uint64) int {
	lo, hi := 0, len(xs)
	for lo < hi {
		m := lo + (hi-lo)/2
		if xs[m+1] < key {
			lo = m + 1
		} else {
			hi = m
		}
	}
	return lo
}

func BeforeStart(xs []uint64, key uint64) int {
	lo, hi := 0, len(xs)
	for lo < hi {
		m := lo + (hi-lo)/2
		if xs[m-1] < key {
			lo = m + 1
		} else {
			hi = m
		}
	}
	return lo
}

func Writes(xs []uint64, key uint64) int {
	lo, hi := 0, len(xs)
	for lo < hi {
		m := lo + (hi-lo)/2
		xs[m] = key
		if xs[m] < key {
			lo = m + 1
		} else {
			hi = m
		}
	}
	return lo
}

// Discarding an out-of-bounds read still panics. Silent elimination is unsound.
func Ignored(xs []uint64, key uint64) int {
	lo, hi := 0, len(xs)
	for lo < hi {
		m := lo + (hi-lo)/2
		_ = xs[hi]
		if xs[m] < key {
			lo = m + 1
		} else {
			hi = m
		}
	}
	return lo
}

func VariableDivisor(xs []uint64, key uint64) int {
	lo, hi := 0, len(xs)
	for lo < hi {
		m := lo + (hi-lo)/lo
		if xs[m] < key {
			lo = m + 1
		} else {
			hi = m
		}
	}
	return lo
}
