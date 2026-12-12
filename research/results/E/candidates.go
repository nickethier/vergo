package main

var leaked []uint64

func leak(xs []uint64)    { leaked = xs }
func discard(xs []uint64) {}

func Leaks(xs []uint64) []uint64 {
	out := make([]uint64, len(xs))
	for i, v := range xs {
		out[i] = v * 2
	}
	leak(out)
	return out
}

func Discards(xs []uint64) []uint64 {
	out := make([]uint64, len(xs))
	for i, v := range xs {
		out[i] = v * 2
	}
	discard(out)
	return out
}

func Reuses(xs []uint64) []uint64 {
	out := xs
	for i, v := range xs {
		out[i] = v * 2
	}
	return out
}

func Renamed(src []uint64) []uint64 {
	dst := make([]uint64, len(src))
	for j, x := range src {
		dst[j] = x * 2
	}
	return dst
}

func WrongDest(xs []uint64) []uint64 {
	out := make([]uint64, len(xs))
	for i, v := range xs {
		xs[i] = v * 2
	}
	return out
}
