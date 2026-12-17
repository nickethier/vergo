// Package frames compares equivalent call shapes independently of Vergo.
package frames

func increment[T ~uint8 | ~uint16](x T) T          { return x + 1 }
func apply[T ~uint8 | ~uint16](x T, f func(T) T) T { return f(x) }
func Inline(x uint8) uint8                         { return x + 1 }
func Direct(x uint8) uint8                         { return increment(x) }
func Callback(x uint8) uint8                       { return apply(x, increment[uint8]) }
func Forward[T ~uint8 | ~uint16](x T) T            { return apply(x, increment[T]) }
func Mixed(x uint8, y uint16) (uint8, uint16) {
	return apply(x, increment[uint8]), apply(y, increment[uint16])
}

func Iterative(n uint16, x, d uint8) uint8 {
	for n != 0 {
		n--
		x++
	}
	return x / d
}
func Recursive(n uint16, x, d uint8) uint8 {
	if n == 0 {
		return x / d
	}
	return Recursive(n-1, x+1, d)
}
func Wrapped(n uint16, x, d uint8) uint8  { return Recursive(n, x, d) }
func Permuted(n uint16, x, d uint8) uint8 { return Recursive(uint16(x), uint8(n), d) }
func OuterLoop(n uint16, x, d uint8) uint8 {
	for n != 0 {
		x = Iterative(1, x, d)
		n--
	}
	return x
}
func OuterTail(n uint16, x, d uint8) uint8 {
	for n != 0 {
		x = Recursive(1, x, d)
		n--
	}
	return x
}
func Discard(n uint16, x, d uint8) uint8 {
	for n != 0 {
		Iterative(1, x, d)
		n--
	}
	return x
}
func Find(xs []uint64, x uint64) int {
	for i, v := range xs {
		if x == v {
			return i
		}
	}
	return -1
}
func Contains(xs []uint64, x uint64) bool { return Find(xs, x) >= 0 }

func repeat(n uint16, x uint8, f func(uint8) uint8) uint8 {
	for n != 0 {
		x = f(x)
		n--
	}
	return x
}
func CallbackLoop(n uint16, x uint8) uint8 { return repeat(n, x, increment[uint8]) }

func NestedCallback(n uint16, x uint8) uint8 {
	for n != 0 {
		x = repeat(1, x, increment[uint8])
		n--
	}
	return x
}

func Guarded(n uint16, x, d uint8) uint8 {
	return Recursive(n, x/d, d)
}
func CheckedContinuation(n uint16, x, d uint8) uint8 {
	for n != 0 {
		x = Iterative(1, x, 1) / d
		n--
	}
	return x
}

func Compared(n uint16, x, d uint8) bool { return Iterative(n, x, d) == d }
