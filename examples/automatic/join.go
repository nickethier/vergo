package automatic

func Triple(a, b, c uint64) (uint64, uint64, uint64) { return b, c, a }
func Pair(a, b uint64) (uint64, uint64)              { return a + b, a - b }
func Join(a, b, c uint64) (uint64, uint64, uint64) {
	x, y, z := Triple(a, b, c)
	u, v := Pair(y, x)
	return z, u, v
}
