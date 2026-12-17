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

func LenFirst(s []uint64) int {
	for i := 0; i < len(s); i++ {
		if s[i] == 3 {
			return i
		}
	}
	return len(s) + MaxInt
}

func AddLeft(s []uint64, x int) {
	for i := 0; i < len(s); i++ {
		s[i] = uint64(1 + x)
	}
}

func Product(s []uint64, x int) {
	for i := 0; i < len(s); i++ {
		s[i] = uint64(x * -1)
	}
}

func Quotient(s []uint64, x int) {
	for i := 0; i < len(s); i++ {
		s[i] = uint64(x / -1)
	}
}

func Shift(s []uint64, x int) {
	for i := 0; i < len(s); i++ {
		s[i] = uint64((x << 1) >> 1)
	}
}

func Divide(s []uint64) int {
	for i := 0; i < len(s); i++ {
		if s[i] != 0 {
			return (-MaxInt - 1) / int(s[i])
		}
	}
	return 0
}

func QuotientBool(s []uint64, x int, _ bool) {
	for i := 0; i < len(s); i++ {
		s[i] = uint64(x / -1)
	}
}

func LenFirstBool(s []uint64, _ bool) int {
	for i := 0; i < len(s); i++ {
		if s[i] == 3 {
			return i
		}
	}
	return len(s) + MaxInt
}

func WrapReverse(s []uint64) []uint64 {
	if len(s)+MaxInt < len(s) {
		return s
	}
	return s[:0]
}

// Source mutation of Wrap: the opposite comparison must expose the spare tail.
func WrapOpposite(s []uint64) []uint64 {
	if MaxInt+len(s) > len(s) {
		return s
	}
	return s[:0]
}

func WrapTwice(s []uint64) []uint64 {
	k := MaxInt + len(s)
	return s[:k+k]
}

func WrapWindow(s []uint64) []uint64 {
	return s[:MaxInt+len(s)]
}

func WrapAllocation(s []uint64) []uint64 {
	return make([]uint64, MaxInt+len(s))
}
