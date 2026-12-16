// Package composition applies one wrapping operation to three different states.
package composition

func Advance(x uint64) uint64 { return x + 1 }

// Tick returns the old count and conditionally commits its successor.
func Tick(m map[bool]uint64, key, enabled bool) uint64 {
	old := m[key]
	if enabled {
		m[key] = Advance(old)
	}
	return old
}

type Cell struct{ N uint64 }

// Update observes the first write through b when both cells alias.
func Update(a, b *Cell, enabled bool) uint64 {
	if a == nil || b == nil {
		return 0
	}
	if enabled {
		a.N = Advance(a.N)
	}
	return Advance(b.N)
}

// Repeat needs n+1 header visits including the last exit test.
func Repeat(n uint8, x uint64) uint64 {
	for n != 0 {
		x = Advance(x)
		n--
	}
	return x
}

// Score counts nonzero bytes in the first two positions. A short slice panics.
func Score(xs []byte, x uint64) uint64 {
	for i := uint8(0); i < 2; i++ {
		if xs[int(i)] != 0 {
			x = Advance(x)
		}
	}
	return x
}
