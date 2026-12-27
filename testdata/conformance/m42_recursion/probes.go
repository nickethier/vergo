package recursion

// Search finds the lower bound in a partitioned half-open window.
func Search(xs []uint64, key uint64, lo, hi uint8) uint8 {
	if lo >= hi {
		return lo
	}
	mid := lo + ((hi - lo) >> 1)
	if xs[int(mid)] < key {
		return Search(xs, key, mid+1, hi)
	}
	return Search(xs, key, lo, mid)
}

func Even(n uint8) bool {
	if n == 0 {
		return true
	}
	return Odd(n - 1)
}

func Odd(n uint8) bool {
	if n == 0 {
		return false
	}
	return Even(n - 1)
}

func Pending(n uint8) uint8 {
	if n == 0 {
		return 0
	}
	return 1 + Pending(n-1)
}
