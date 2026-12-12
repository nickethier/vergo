// Package scalars supplies both the source for extraction and the compiled
// reference functions. Keep these within Vergo's single-result scalar subset.
package scalars

func Arithmetic(a, b uint64, choose bool) uint64 {
	if choose {
		return (a + b) * 3
	}
	return (a - b) * 5
}

// SwapMerge needs two simultaneous phi assignments at the join.
func SwapMerge(a, b uint64, choose bool) uint64 {
	if choose {
		a, b = b, a
	}
	return a*7 + b
}

func Nested(a, b uint64, choose bool) uint64 {
	x := a
	if choose {
		if a < b {
			x = b - a
		} else if a > b {
			x = a - b
		}
	} else if a >= 7 {
		x = b
	}
	return x + 1
}

func Predicate(a, b uint64, choose bool) bool {
	if !choose {
		return a == b || a <= 3
	}
	return a != b && (a > b || b >= 42)
}

func Flags(a, b uint64, choose bool) bool {
	return !(choose == (a < b)) != (a == 0)
}

func DivRem(a, b uint64, choose bool) uint64 {
	if choose {
		return a / b
	}
	return a % b
}

// Ignoring a result must not suppress an executed divide-by-zero panic.
func Ignored(a, b uint64, choose bool) uint64 {
	if choose {
		_ = a / b
	}
	return a
}

func ShortCircuit(a, b uint64, choose bool) bool {
	if choose {
		return b != 0 && a/b == 2
	}
	return b == 0 || a%b != 1
}
