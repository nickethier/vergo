package composition

func divide(x, d uint64) uint64 { return x / d }

func Risky(m map[bool]uint64, d uint64) uint64 {
	m[true] = 1
	return divide(m[true], d)
}

func Cycle(m map[bool]uint64, n uint8) {
	for n > 0 {
		m[true]++
		n--
	}
}

func LateWrite(m, other map[bool]uint64, key bool) {
	if key {
		m[key] = Advance(m[key])
		other[key] = 0
	}
}
