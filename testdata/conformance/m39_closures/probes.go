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
