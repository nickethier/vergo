package closures

func sortThree(a, b, c uint64, less func(uint64, uint64) bool) (uint64, uint64, uint64) {
	if less(b, a) {
		a, b = b, a
	}
	if less(c, b) {
		b, c = c, b
	}
	if less(b, a) {
		a, b = b, a
	}
	return a, b, c
}

func Sort3(a, b, c uint64, desc bool) (uint64, uint64, uint64) {
	return sortThree(a, b, c, func(x, y uint64) bool {
		if desc {
			return x > y
		}
		return x < y
	})
}

func ascending(a, b uint64) bool                         { return a < b }
func Ascending3(a, b, c uint64) (uint64, uint64, uint64) { return sortThree(a, b, c, ascending) }

func Divide(x, d uint64) uint64 {
	quotient := func(a uint64) uint64 { return a / d }
	return quotient(x)
}

func Mutable(x uint64) uint64 {
	f := func() uint64 { x++; return x }
	return f()
}

func Rebound(x uint64) uint64 {
	f := func() uint64 { return x }
	x++
	return f()
}

func Unknown(x uint64, f func(uint64) uint64) uint64 { return f(x) }

func apply(x uint64, f func(uint64) uint64) uint64 { return f(x) }

func Both(x, y, z uint64) (uint64, uint64) {
	return apply(x, func(a uint64) uint64 { return a + y - z }), apply(x, func(a uint64) uint64 { return z - a + y })
}

func Nil(x uint64) uint64 { return apply(x, nil) }
