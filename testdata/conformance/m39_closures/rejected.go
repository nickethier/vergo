package closures

func Escape(a uint64) func() uint64 { _, next := counter(a); return next }
func branch(a uint64) uint64 {
	_, next := counter(a)
	if a == 0 {
		return next()
	}
	return a
}
func unsafePair(n uint64) (func(uint64) uint64, func() uint64) {
	return func(x uint64) uint64 { n /= x; return n }, func() uint64 { return n }
}
func Partial(a uint64) uint64    { div, _ := unsafePair(a); div(a); return a }
func use(f func() uint64) uint64 { return f() }
func Forward(a uint64) uint64    { _, next := counter(a); return use(next) }

func split(n uint64) (func() uint64, func() uint64) {
	m := n
	return func() uint64 { n++; return n }, func() uint64 { m++; return m }
}

func TwoCells(a uint64) uint64 {
	first, second := split(a)
	first()
	return second()
}

func looping(n uint64) (func(uint64) uint64, func() uint64) {
	return func(limit uint64) uint64 {
		for n < limit {
			n++
		}
		return n
	}, func() uint64 { return n }
}

func Cyclic(n uint64) uint64 {
	raise, _ := looping(n)
	return raise(5)
}
