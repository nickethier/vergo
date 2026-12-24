package looporacle

// position returns from inside its loop and after it.
func position(xs []uint16, x uint16) int {
	for i := range xs {
		if xs[i] == x {
			return i
		}
	}
	return -1
}

// grow can also return before its loop starts.
func grow(n uint8) uint16 {
	if n > 200 {
		return 7
	}
	d := uint16(1)
	for i := uint8(0); i < n; i++ {
		d *= 3
		if d > 1000 {
			return 1000
		}
	}
	return d
}

func search(xs []uint16, f func(uint16) bool) int {
	for i := range xs {
		if f(xs[i]) {
			return i
		}
	}
	return -1
}

// The called loop takes a function.
func Above(xs []uint16) int { return search(xs, func(x uint16) bool { return x > 5 }) + 1 }

// The argument is an element that was checked before the call.
func FirstAt(xs []uint16, i int) bool {
	if i >= len(xs) {
		return true
	}
	return position(xs, xs[i]) <= i
}

// The caller decides on the result, then uses it and an earlier element again.
func Decide(xs []uint16, n uint8) uint16 {
	first := xs[0]
	d := grow(n)
	if d > 100 {
		return d - first
	}
	if d == 1 {
		return first
	}
	return d + d
}

// The element that the result selects may not exist.
func Follow(xs []uint16, x uint16) uint16 { return xs[position(xs, x)] }

// The call is skipped for some inputs.
func Either(n uint8) bool { return n == 3 || grow(n) == 9 }
