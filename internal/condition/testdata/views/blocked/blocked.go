package blocked

func Offset(xs []uint64, i uint64) uint64      { return xs[i+1] }
func Full(xs []uint64, lo, hi uint64) []uint64 { return xs[lo:hi:hi] }
func Mutate(xs []uint64) uint64                { xs[0] = 1; return xs[0] }
func Other(xs []uint64) uint64                 { return xs[1] }
func Changed(xs []uint64) uint64 {
	if len(xs) == 0 {
		return 0
	}
	return Other(xs)
}
func Shadow(xs []uint64) uint64 {
	if len := func([]uint64) int { return 1 }; len(xs) == 0 {
		return 0
	}
	return xs[0]
}
func Partial(xs []uint64) uint64 {
	if len(xs) == 0 {
		return xs[0]
	}
	return xs[0]
}
