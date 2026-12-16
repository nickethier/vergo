package stable

func Sum(a, b uint8) uint8 {
	m := map[bool]uint8{false: a, true: b}
	var total uint8
	for _, v := range m {
		total += v
	}
	return total
}

func First() bool {
	m := map[bool]uint8{false: 0, true: 1}
	for k := range m {
		return k
	}
	return false
}

func Mutate() uint8 {
	m := map[bool]uint8{false: 1, true: 2}
	var total uint8
	for k, v := range m {
		delete(m, k)
		total += v
	}
	return total
}
