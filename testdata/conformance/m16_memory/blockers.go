package memory

var global *Cell

func Escape(a, b *Cell) { global = b }
func Late(a, b *Cell)   { a.N++; b.N++ }
func Choose(a, b *Cell, first bool) uint64 {
	if first {
		b = a
	}
	return b.N
}

type Empty struct{}

func Zero(a, b *Empty) bool { return a == b }
