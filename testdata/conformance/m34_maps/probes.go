package counts

func Count(xs []byte, key byte) uint16 {
	m := make(map[byte]uint16)
	for _, x := range xs {
		m[x]++
	}
	return m[key]
}

func Words(a, b string, n uint8) (uint8, bool) {
	m := make(map[string]uint8)
	m[a] = n
	m[b]++
	v, ok := m[a]
	return v, ok
}

func Remove(a, b int, reset bool) (int32, bool) {
	m := make(map[int]int32)
	m[a] = 0
	if reset {
		clear(m)
	} else {
		delete(m, b)
	}
	v, ok := m[a]
	return v, ok
}

func Nil(k string, write bool) (uint8, bool) {
	var m map[string]uint8
	if write {
		m[k] = 0
	}
	clear(m)
	delete(m, k)
	v, ok := m[k]
	return v, ok
}

func First() int {
	m := map[int]int{1: 1}
	for k := range m {
		return k
	}
	return 0
}

func Tags(k string, n uint8) uint16 {
	m := make(map[string]uint16)
	for i := uint8(0); i < n; i++ {
		m["\xff"]++
	}
	return m[k]
}

func Cross(xs []byte, k byte) uint16 {
	m := make(map[byte]uint16)
	for _, x := range xs {
		m[k] = m[x] + 1
	}
	return m[k]
}
