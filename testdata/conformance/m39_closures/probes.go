package closures

func counter(n uint64) (func(uint64) uint64, func() uint64) {
	return func(step uint64) uint64 { n += step; return n }, func() uint64 { n++; return n }
}

func Observe(a, b, step uint64) (uint64, uint64, uint64) {
	add, next := counter(a)
	other, peek := counter(b)
	add(step)
	other(2)
	shared := next()
	separate := peek()
	return shared, separate, add(step)
}

func adjustable(n uint64) (func(uint64) uint64, func() uint64) {
	return func(delta uint64) uint64 {
		if n < delta {
			n += delta
			return n
		}
		n -= delta
		return n
	}, func() uint64 { n++; return n }
}

func Adjust(a, b, step uint64) (uint64, uint64, uint64) {
	left, nextLeft := adjustable(a)
	right, nextRight := adjustable(b)
	first := left(step)
	right(step)
	return first, nextRight(), nextLeft()
}
