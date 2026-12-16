package mutable

func Nested(m map[bool]uint64, n uint8) {
	for n > 0 {
		for k := n; k > 0; k-- {
			m[true]++
		}
		n--
	}
}

func Escape(m, other map[bool]uint64, n uint8) {
	for n > 0 {
		m[true]++
		m = other
		n--
	}
}
