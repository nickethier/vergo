package fixtures

func Fits(c, u, r uint64) bool { return u <= c && r <= c-u }

func FitsWrap(c, u, r uint64) bool { return u+r <= c }

func FitsRewrite(c, u, r uint64) bool {
	if u > c {
		return false
	}
	return r <= c-u
}

func Quot(n, d uint64) uint64 { return n / d }

func Sum8(n uint8) uint8 {
	var s uint8
	for i := uint8(0); i < n; i++ {
		s += i
	}
	return s
}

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

func Twice(xs []uint64) []uint64 {
	out := make([]uint64, len(xs))
	for i, v := range xs {
		out[i] = v * 2
	}
	return out
}

func Touch(a, b *uint64) uint64 {
	(*a)++
	return *b
}

func AppendRead(a, b []uint64) uint64 {
	_ = append(a, 9)
	return b[0]
}

type Pool struct {
	A, B uint64
}

func Move(p Pool, n uint64) (Pool, bool) {
	if p.A < n || n > ^uint64(0)-p.B {
		return p, false
	}
	return Pool{p.A - n, p.B + n}, true
}
