package looporacle

func add(n uint8, delta uint64) uint64 {
	var sum uint64
	for n != 0 {
		sum += delta
		n--
	}
	return sum
}

// Exercise a skipped call, a zero-trip helper, a nontrivial argument
// preserved across inner iterations and two uses of the same result.
func Cascade(n uint8, x uint64) uint64 {
	for n != 0 {
		n--
		if n != 1 {
			a := add(n, x+1)
			x = x + a + a
		}
	}
	return x
}

func Discard(n uint16) uint16 {
	for n != 0 {
		add(uint8(n), 1)
		n--
	}
	return n
}
