package stable

// Sum3 reduces three payloads. Every visiting order yields the same total.
func Sum3(a, b, c uint8) uint8 {
	m := map[uint8]uint8{1: a, 2: b, 3: c}
	var total uint8
	for _, v := range m {
		total += v
	}
	return total
}

// Order encodes the visited keys in base 4. Each of the six orders of
// the three keys has a distinct encoding.
func Order() uint8 {
	m := map[uint8]uint8{1: 0, 2: 0, 3: 0}
	var seq uint8
	for k := range m {
		seq = seq*4 + k
	}
	return seq
}

// Twice compares the first keys of two traversals of one unchanged map.
// Each traversal chooses its order independently.
func Twice() bool {
	m := map[uint8]uint8{1: 0, 2: 0, 3: 0}
	var a, b uint8
	for k := range m {
		a = k
		break
	}
	for k := range m {
		b = k
		break
	}
	return a == b
}

// Rewrite writes between two traversals.
func Rewrite() uint8 {
	m := map[uint8]uint8{1: 1, 2: 2, 3: 3}
	var total uint8
	for k := range m {
		m[k] = 0
		break
	}
	for _, v := range m {
		total += v
	}
	return total
}
