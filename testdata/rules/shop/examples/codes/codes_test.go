package codes

// A code has parts with a slash between them, such as shop/12/box. A slash after
// an odd number of carets does not end a part.

func nextPart(s string, from int) (int, bool) {
	for i := from; i < len(s)-1; i++ {
		if s[i] != '/' {
			continue
		}
		j := i - 1
		for j >= 0 && s[j] == '^' {
			j--
		}
		if (i-j)%2 == 0 {
			continue
		}
		return i + 1, false
	}
	return len(s), true
}

func CountParts(s string) int {
	n := 1
	from, end := nextPart(s, 0)
	for !end {
		n++
		from, end = nextPart(s, from)
	}
	return n
}

func Starts(s string) []int {
	out := []int{0}
	from, end := nextPart(s, 0)
	for !end {
		out = append(out, from)
		from, end = nextPart(s, from)
	}
	return out
}

func alike(a, b string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := 0; i < len(a); i++ {
		x, y := a[i], b[i]
		if 'A' <= x && x <= 'Z' {
			x += 'a' - 'A'
		}
		if 'A' <= y && y <= 'Z' {
			y += 'a' - 'A'
		}
		if x != y {
			return false
		}
	}
	return true
}

// LastInCommon counts the parts that are alike from the end.
func LastInCommon(a, b string) int {
	p, q := Starts(a), Starts(b)
	i, j := len(p)-1, len(q)-1
	if !alike(a[p[i]:], b[q[j]:]) {
		return 0
	}
	n := 1
	for i > 0 && j > 0 {
		if !alike(a[p[i-1]:p[i]], b[q[j-1]:q[j]]) {
			break
		}
		n++
		i--
		j--
	}
	return n
}

func Under(parent, code string) bool {
	return LastInCommon(parent, code) == CountParts(parent)
}

func upper(s string) string {
	b := []byte(s)
	for i, c := range b {
		if 'a' <= c && c <= 'z' {
			b[i] = c - 'a' + 'A'
		}
	}
	return string(b)
}

// A code is under itself, in lower or upper case.
func RuleCodeUnderItself(s string) bool {
	return Under(s, s) && Under(s, upper(s))
}

func RuleCodePartsInUpper(s string) bool {
	return CountParts(upper(s)) == len(Starts(s))
}
