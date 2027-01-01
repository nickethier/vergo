package divsafe

func Guarded(x, y uint8) bool { return y != 0 && x/y > 0 }

func Modulo(x, y uint64) uint64 {
	if y == 0 {
		return x
	}
	return x % y
}
