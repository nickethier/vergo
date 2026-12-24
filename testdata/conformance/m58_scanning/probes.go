// Package scanning walks through strings the way small parsers do.
package scanning

// Trim drops leading spaces. The loop keeps the rest of the string.
func Trim(s string) string {
	for len(s) > 0 && s[0] == ' ' {
		s = s[1:]
	}
	return s
}

// Cut splits s before its first comma.
func Cut(s string) (field, rest string) {
	i := 0
	for i < len(s) && s[i] != ',' {
		i++
	}
	return s[:i], s[i:]
}

// Shared returns the length of the longest common prefix.
func Shared(a, b string) int {
	n := 0
	for n < len(a) && n < len(b) && a[n] == b[n] {
		n++
	}
	return n
}

// Digits returns the number at the start of s and what follows it. It returns
// from inside the loop when the number is too long.
func Digits(s string) (digits, rest string, ok bool) {
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return s[:i], s[i:], i > 0
		}
		if i == 4 {
			return "", s, false
		}
	}
	return s, "", len(s) > 0
}

// Last returns the text after the last separator that something follows.
func Last(s string, sep byte) string {
	last, start := s, 0
	for i := 0; i < len(s); i++ {
		if s[i] == sep && i+1 < len(s) {
			start = i + 1
			last = s[start:]
		}
	}
	return last
}

// Chunks counts the pieces of n bytes in s. It panics when the last piece is
// short, and it never ends when n is zero.
func Chunks(s string, n int) int {
	count := 0
	for s != "" {
		s = s[n:]
		count++
	}
	return count
}

func ordered(a, b string) bool { return a == b || a != "" && a < b }

// Ascending counts how many leading pieces of n bytes are in order. The helper
// takes two strings.
func Ascending(s string, n int) int {
	count, last := 0, ""
	for n > 0 && len(s) >= n && ordered(last, s[:n]) {
		last, s = s[:n], s[n:]
		count++
	}
	return count
}

// Double builds a string in a loop.
func Double(s string) string {
	out := ""
	for i := 0; i < len(s); i++ {
		out += s[i:i+1] + s[i:i+1]
	}
	return out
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
