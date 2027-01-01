// Package views checks partial Go operations independently of stored values.
package views

func Lookup(xs []uint64, i uint64) uint64        { return xs[i] }
func First(xs []uint64) uint64                   { return xs[0] }
func Window(xs []uint64, lo, hi uint64) []uint64 { return xs[lo:hi] }
func Deref(p *uint64) uint64                     { return *p }

func Guarded(xs []uint64) uint64 {
	if len(xs) == 0 {
		return 0
	}
	return xs[0]
}

func Process(xs []uint64) uint64 {
	if len(xs) == 0 {
		return 0
	}
	return First(xs)
}
