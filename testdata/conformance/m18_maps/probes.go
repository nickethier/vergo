package counts

func Increment(m map[bool]uint64, key bool) {
	m[key]++
}

func Observe(m map[bool]uint64, key bool) (uint64, bool) {
	n, ok := m[key]
	return n, ok
}

func Remove(m, other map[bool]uint64, key bool) (uint64, bool) {
	delete(m, key)
	n, ok := other[key]
	return n, ok
}

func First(m map[bool]uint64) bool {
	for k := range m {
		return k
	}
	return false
}

func Late(m, other map[bool]uint64) {
	m[true] = 1
	other[false] = 2
}
