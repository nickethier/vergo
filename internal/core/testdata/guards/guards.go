package guards

const MaxInt = int(^uint(0) >> 1)

func E(s []uint64) int {
	for i := 0; i < len(s); i++ {
		if s[i] == 3 {
			return i
		}
	}
	return MaxInt + len(s)
}

func W(s []uint64, x int) {
	for i := 0; i < len(s); i++ {
		s[i] = uint64(x + 1)
	}
}

// An unused parameter changes the selected loop adapter.
func B(s []uint64, x int, _ bool) {
	for i := 0; i < len(s); i++ {
		s[i] = uint64(x + 1)
	}
}

func Wrap(s []uint64) []uint64 {
	if MaxInt+len(s) < len(s) {
		return s
	}
	return s[:0]
}
