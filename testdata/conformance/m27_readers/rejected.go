package readers

func write(c *Cell) uint64 { c.N++; return c.N }

func Unsafe(a, b *Cell) uint64 { return read(b) }

func Mutate(a, b *Cell) uint64 {
	if b == nil {
		return 0
	}
	return write(b)
}

func erase(m map[bool]uint64) uint64 { delete(m, true); return 0 }

func Remove(m map[bool]uint64) uint64 { return erase(m) }

func head(xs []byte) byte { return xs[0] }

func Fault(xs []byte) byte {
	var x byte
	for i := uint8(0); i < 2; i++ {
		x = head(xs)
	}
	return x
}
