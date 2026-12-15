package flow

// Loop composition does not allow indirect calls or pointer writes.
func Indirect(x uint8, f func(uint8) uint8) uint8 {
	for i := 0; i < 2; i++ {
		x = f(x)
	}
	return x
}

func Pointer(p *uint8) {
	for i := 0; i < 2; i++ {
		(*p)++
	}
}

// Irreducible has two entries into a cycle. Neither block dominates the other.
func Irreducible(left bool, n uint32) uint32 {
	if left {
		goto first
	}
	goto second
first:
	if n == 0 {
		return 1
	}
	n--
second:
	if n == 0 {
		return 2
	}
	n--
	goto first
}
