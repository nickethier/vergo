package sum

func Sum8(n uint8) uint8 {
	var s uint8
	for i := uint8(0); i < n; i++ {
		s += i
	}
	return s
}
