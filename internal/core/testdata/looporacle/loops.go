// Package looporacle supplies the same Go functions to the compiler and the
// native differential test. All arithmetic that can overflow has a fixed width.
package looporacle

// Five headers require more than two tag bits. The first two accumulators
// both survive the middle loop, which changes only the flag and its index.
func Five(n int, seed uint8) (uint8, int16, bool) {
	a, b, flag := seed, int16(-32765), false
	for i := 0; i < n; i++ {
		a += 17
	}
	for i := 0; i < n; i++ {
		b -= int16(a)
	}
	for i := 0; i < n; i++ {
		flag = !flag
	}
	for i := 0; i < n; i++ {
		a ^= uint8(b)
	}
	for i := 0; i < n; i++ {
		b += int16(a)
	}
	return a, b, flag
}

// A value computed before entering the middle loop survives the entire
// subtree, and the middle-loop snapshot changes on every inner-loop entry.
func Cube(n int, sum uint32) uint32 {
	for i := 0; i < n; i++ {
		outer := sum + uint32(i)
		for j := 0; j < n; j++ {
			middle := sum ^ uint32(j)
			for k := 0; k < n; k++ {
				sum = sum*3 + uint32(k)
			}
			sum += middle
		}
		sum ^= outer
	}
	return sum
}

// Each back edge has different simultaneous phi operands.
func Rotate(n int, a, b, c int8) (int8, int8, int8) {
	for n > 0 {
		n--
		if n&1 == 0 {
			a, b, c = b, c, a
			continue
		}
		a, b, c = c, a+1, b-1
	}
	return a, b, c
}

// Neither branch's loop dominates the common suffix. An early return before
// any header should succeed even with zero fuel.
func Fork(n int, left bool, x uint16) uint16 {
	if n < 0 {
		return x
	}
	if left {
		for i := 0; i < n; i++ {
			x *= 3
		}
	} else {
		for i := 0; i < n; i++ {
			x ^= uint16(i)
		}
	}
	for i := 0; i < n; i++ {
		x += 5
	}
	return x
}

// The read must happen before entering the inner loop, including when that
// loop does no work. Its checked result is used only after the inner loop.
func Prefix(xs []uint64, n int) uint64 {
	var sum uint64
	for i := 0; i < n; i++ {
		v := xs[i]
		for j := 0; j < i; j++ {
			sum ^= uint64(j)
		}
		sum += v
	}
	return sum
}
