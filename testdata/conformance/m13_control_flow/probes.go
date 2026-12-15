// Package flow exercises loop composition with arbitrary unsigned accumulators.
package flow

func Sequential(x, a, b uint8) uint8 {
	for i := uint8(0); i < a&1; i++ {
		x += 3
	}
	for j := uint8(0); j < b&1; j++ {
		x *= 2
	}
	return x
}

func Nested(x uint8) uint8 {
	for i := uint8(0); i < 2; i++ {
		for j := uint8(0); j <= i; j++ {
			x += 3
		}
	}
	return x
}

func Early(x uint64, stop uint8) uint64 {
	for i := uint8(0); i < 2; i++ {
		if i == stop {
			return x
		}
		x++
	}
	return x
}

func BackEdges(x uint64) uint64 {
	i := uint8(0)
	for i < 3 {
		if i == 0 {
			i += 2
			x += 4
			continue
		}
		x += 3
		i++
	}
	return x
}
