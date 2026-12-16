package deletion

import "slices"

func Delete(x, low, high []uint64) []uint64 {
	y := make([]uint64, len(x))
	copy(y, x)
	return slices.Delete(y, len(low), len(high))
}

func Borrow(x []uint64) []uint64 {
	return slices.Delete(x, 0, 1)
}

func ClearData(x []uint64) []uint64 {
	y := make([]uint64, len(x))
	z := append(y[:0], x...)
	clear(z[:])
	return z
}
