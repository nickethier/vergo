package versions

import "strings"

// digits splits s after the digits that it starts with.
func digits(s string) (string, string) {
	i := 0
	for i < len(s) && s[i] >= '0' && s[i] <= '9' {
		i++
	}
	return s[:i], s[i:]
}

// Release calls the same loop twice and uses the first result for the second
// call.
func Release(v string) (major, minor string, ok bool) {
	major, rest := digits(v)
	if major == "" || rest == "" || rest[0] != '.' {
		return "", "", false
	}
	minor, rest = digits(rest[1:])
	return major, minor, minor != "" && rest == ""
}

func trim(s string) string {
	for s != "" && s[0] == ' ' {
		s = s[1:]
	}
	return s
}

// Letters calls a loop before its own loop and on every pass.
func Letters(s string) int {
	n := 0
	for s = trim(s); s != ""; s = trim(s[1:]) {
		n++
	}
	return n
}

// Total calls a loop that calls a loop.
func Total(s string, passes int) int {
	n := 0
	for range passes {
		n += Letters(s) + Letters(trim(s))
	}
	return n
}

// Later calls a loop on one branch only.
func Later(s string, skip bool) bool {
	if skip {
		return s == ""
	}
	return trim(s) == "" || trim(s[1:]) == ""
}

func share(n, d int) int { return n / d }

// Share can panic before, between and after its loops.
func Share(s string, i, d int) int {
	first := s[i]
	n := share(Letters(s), d)
	if s = trim(s); first == ' ' {
		return n
	}
	return n + int(s[n])
}

func halve(n, d uint16) uint16 {
	for n > 1 {
		n /= d
	}
	return n
}

// Halves calls a loop that can panic itself.
func Halves(n, d uint16) uint16 { return halve(n, d) + halve(n+1, d) }

type version struct {
	major, minor string
	extra        int
}

func parse(s string) (v version, ok bool) {
	v.major, s = digits(s)
	v.minor, s = digits(trim(s))
	v.extra = Letters(s)
	return v, v.major != ""
}

// Newer uses structs that two calls return.
func Newer(a, b string) bool {
	x, ok := parse(a)
	y, known := parse(b)
	return ok && (!known || x.major > y.major || x.major == y.major && x.extra > y.extra)
}

// Most uses a struct that a call in its loop returns.
func Most(s string, n int) int {
	most := 0
	for i := range n {
		if v, ok := parse(s[i:]); ok && v.extra >= most {
			most = v.extra + len(v.minor)
		}
	}
	return most
}

type limits struct {
	words []uint64
	each  int
}

// Over calls a loop from the loop of a method that reads its receiver.
func (l *limits) Over(s string) int {
	over := 0
	for _, w := range l.words {
		if Letters(s)*l.each > int(w%100) {
			over++
		}
	}
	return over
}

// Folder is what comes before the last slash. Go searches from the end in a
// loop.
func Folder(path string) string {
	return path[:strings.LastIndex(path, "/")+1]
}

// Same reads two slices in one loop.
func Same(a, b []int) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func has(x int, xs []int) bool {
	for _, y := range xs {
		if x == y {
			return true
		}
	}
	return false
}

// Within passes its second slice to a loop on every pass.
func Within(xs, ys []int) bool {
	for _, x := range xs {
		if !has(x, ys) {
			return false
		}
	}
	return true
}

// Mutual passes two slices to the same loop in both orders.
func Mutual(a, b []int) bool { return Within(a, b) && Within(b, a) }

// Level calls a function with two slices once.
func Level(a, b []int) bool { return Same(b, a) || len(a) > len(b) }
