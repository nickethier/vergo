package memory

var global *Cell

func Escape(a, b *Cell) { global = b }

type Empty struct{}

func Zero(a, b *Empty) bool { return a == b }
