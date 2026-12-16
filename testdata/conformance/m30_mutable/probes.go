package mutable

func Cycle(m map[bool]uint64, n uint8) {
	for n > 0 {
		m[true]++
		n--
	}
}

type Cell struct{ N uint64 }

func Advance(a, b *Cell, n uint8) {
	for n > 0 {
		if n == 1 {
			b.N++
			return
		}
		a.N++
		n--
	}
}

func Bump(xs []uint64, n uint8) {
	for n > 0 {
		xs[0]++
		n--
	}
}
