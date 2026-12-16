package readers

type Cell struct{ N uint64 }

func read(c *Cell) uint64 { return c.N }

func Observe(a, b *Cell, enabled bool) uint64 {
	if a == nil || b == nil {
		return 0
	}
	if enabled {
		a.N++
	}
	return read(b)
}

func lookup(m map[bool]uint64, key bool) uint64 { return m[key] }

func Inspect(m, other map[bool]uint64, key, enabled bool) uint64 {
	if enabled {
		m[key] = 7
	}
	return lookup(other, key)
}

func size(xs []byte) uint64 { return uint64(len(xs)) }

func Sized(xs []byte, x uint64) uint64 {
	for i := uint8(0); i < 2; i++ {
		x += size(xs)
	}
	return x
}
