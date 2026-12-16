package failure

func divide(x, d uint64) uint64 { return x / d }
func advance(x uint64) uint64 { return x + 1 }

func Risky(m map[bool]uint64, d uint64) uint64 {
	m[true] = 1
	return divide(m[true], d)
}

func LateWrite(m, other map[bool]uint64, key bool) {
	if key {
		m[key] = advance(m[key])
		other[key] = 0
	}
}

func Escape(m map[bool]uint64) map[bool]uint64 { return m }
func Iterate(m map[bool]uint64) uint64 {
	for _, v := range m {
		return v
	}
	return 0
}
