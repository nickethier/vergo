package alias

func Slide(x []uint64) []uint64 {
	y := make([]uint64, len(x)+1)
	copy(y, x)
	old := y[1:]
	n := copy(y[1:], y)
	return old[:n]
}

func Watch(x []uint64) []uint64 {
	y := make([]uint64, 4)
	old := y[1:3]
	_ = append(y[1:2:3], x...)
	return old
}

func Borrow(x []uint64) []uint64 {
	copy(x[1:], x)
	return x
}

func Split(x []uint64) []uint64 {
	y := make([]uint64, 4)
	z := append(y[:1], x...)
	copy(z, x)
	return y
}
