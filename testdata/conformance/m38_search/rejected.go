package search

func Mutable(xs []byte, n byte) int {
	return slicesIndex(xs, func(x byte) bool { n++; return x == n })
}

func slicesIndex[T any](xs []T, pred func(T) bool) int {
	for i, x := range xs {
		if pred(x) {
			return i
		}
	}
	return -1
}

func Partial(xs []byte, n byte) int {
	return slicesIndex(xs, func(x byte) bool { return n/x == 0 })
}

func Unknown(xs []byte, pred func(byte) bool) int {
	return slicesIndex(xs, pred)
}

func Nil(xs []byte) int { return slicesIndex(xs, nil) }

func Twice(xs []byte) int { return slicesIndex(xs, nonzero) + slicesIndex(xs, nonzero) }

func (t *Threshold) pointer(x byte) bool { return x == byte(*t) }

func Borrow(xs []byte, t Threshold) int { return slicesIndex(xs, t.pointer) }
