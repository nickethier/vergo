package fuel

func Advance(n uint8, x uint64) uint64 {
	for n != 0 {
		x++
		n--
	}
	return x
}

func Repeat(n uint8, x uint64) uint64 {
	for n != 0 {
		x = Advance(2, x)
		n--
	}
	return x
}

func Twice(n uint8, x uint64) uint64 {
	for n != 0 {
		x = Advance(n, x)
		x = Advance(1, x)
		n--
	}
	return x
}
