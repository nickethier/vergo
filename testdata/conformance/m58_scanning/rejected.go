package scanning

func digit(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

// Fields calls a function with a loop from its own loop.
func Fields(s string) int {
	count, start := 0, 0
	for i := 0; i < len(s); i++ {
		if s[i] == '.' {
			if digit(s[start:i]) {
				count++
			}
			start = i + 1
		}
	}
	return count
}

// Pair calls functions with loops twice.
func Pair(a, b string) bool { return digit(a) && digit(b) }

// Bytes shortens a slice, which leaves spare capacity behind it.
func Bytes(b []byte) int {
	n := 0
	for len(b) > 0 {
		b = b[:len(b)-1]
		n++
	}
	return n
}

func follows(s, prefix string) bool {
	return len(s) >= len(prefix) && s[:len(prefix)] == prefix
}

// Repeats calls a function that slices a string from its loop. Vergo cannot
// see that the slice expression never panics.
func Repeats(s, unit string) int {
	count := 0
	for unit != "" && follows(s, unit) {
		s = s[len(unit):]
		count++
	}
	return count
}
