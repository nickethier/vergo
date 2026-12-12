package fixtures

// Equivalent rewrites for the repair phase of the proof pilot.
func Sum8Rewrite(n uint8) uint8 {
	var s uint8
	for i := uint8(0); i < n; i++ {
		s = i + s
	}
	return s
}

func LowerBoundRewrite(xs []uint64, key uint64) int {
	lo, hi := 0, len(xs)
	for lo < hi {
		m := lo + (hi-lo)/2
		if key > xs[m] {
			lo = m + 1
		} else {
			hi = m
		}
	}
	return lo
}

func MoveRewrite(p Pool, n uint64) (Pool, bool) {
	if n > p.A || p.B > ^uint64(0)-n {
		return p, false
	}
	return Pool{p.A - n, p.B + n}, true
}
