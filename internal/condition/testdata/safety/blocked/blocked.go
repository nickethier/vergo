package blocked

func Signed(x, y int64) int64           { return x / y }
func Read(xs []uint64, i uint64) uint64 { return xs[i] }
func Indirect(x, y uint8) uint8         { return 1 / (x / y) }
func Branch(x, y uint8) uint8 {
	if x/y > 1 {
		return y % x
	}
	return y
}

func Window(xs []uint64, i uint64) uint64 { return uint64(len(xs[:i])) }
func Dereference(p *uint64) uint64        { return *p }
