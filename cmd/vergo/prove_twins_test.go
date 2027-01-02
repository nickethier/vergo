package main

import "testing"

const twinSource = `package pay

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

func lower(s string) string {
	b := []byte(s)
	for i, c := range b {
		if 'A' <= c && c <= 'Z' {
			b[i] = c + 'a' - 'A'
		}
	}
	return string(b)
}

// plain writes a space for an underscore.
func plain(s string) string {
	b := []byte(s)
	for i, c := range b {
		if c == '_' {
			b[i] = ' '
		}
	}
	return string(b)
}

// upperTilde is upper, but it also changes a tilde to a caret.
func upperTilde(s string) string {
	b := []byte(s)
	for i, c := range b {
		if 'a' <= c && c <= 'z' {
			b[i] = c - 'a' + 'A'
		} else if c == '~' {
			b[i] = '^'
		}
	}
	return string(b)
}

// plainSlash writes a slash for a backslash.
func plainSlash(s string) string {
	b := []byte(s)
	for i, c := range b {
		if c == '\\' {
			b[i] = '/'
		}
	}
	return string(b)
}

// alikeMostly is alike, but not for z.
func alikeMostly(a, b string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := 0; i < len(a); i++ {
		x, y := a[i], b[i]
		if 'A' <= x && x <= 'Y' {
			x += 'a' - 'A'
		}
		if 'A' <= y && y <= 'Y' {
			y += 'a' - 'A'
		}
		if x != y {
			return false
		}
	}
	return true
}

func UnderMostly(a, b string) bool {
	p, q := Starts(a), Starts(b)
	return alikeMostly(a[p[len(p)-1]:], b[q[len(q)-1]:])
}

// startsLate is off by one for a start at 9.
func startsLate(s string) []int {
	out := []int{0}
	from, end := nextPart(s, 0)
	for !end {
		if from == 9 {
			out = append(out, from+1)
		} else {
			out = append(out, from)
		}
		from, end = nextPart(s, from)
	}
	return out
}

// startsBack goes back to 2 for a start at 7.
func startsBack(s string) []int {
	out := []int{0}
	from, end := nextPart(s, 0)
	for !end {
		if from == 7 {
			out = append(out, 2)
		} else {
			out = append(out, from)
		}
		from, end = nextPart(s, from)
	}
	return out
}

func lastBy(p, q []int, a, b string) bool {
	for i := len(p) - 1; i > 0; i-- {
		if !alike(a[p[i-1]:p[i]], b[q[i-1]:q[i]]) {
			return false
		}
	}
	return true
}

func UnderLate(a, b string) bool { return lastBy(startsLate(a), Starts(b), a, b) }

func UnderBack(a, b string) bool { return lastBy(startsBack(a), startsBack(b), a, b) }

// UnderPast reads one start too many if there are five.
func UnderPast(a, b string) bool {
	p, q := Starts(a), Starts(b)
	i := len(p) - 1
	if len(p) == 5 {
		i++
	}
	return alike(a[p[i]:], b[q[i]:])
}
`

const twinTests = `package pay

func RuleUnderItselfInUpper(s string) bool {
	return Under(s, s) && Under(s, upper(s))
}

func RuleLowerOverItself(s string) bool {
	return Under(lower(s), s)
}

func RuleStartsSameInUpper(s string) bool {
	return len(Starts(upper(s))) == len(Starts(s))
}

func RuleCountSamePlain(s string) bool {
	return CountParts(plain(s)) == len(Starts(s))
}
`

const wrongTwinTests = `package pay

func RuleFalseUpperTilde(s string) bool {
	return Under(s, upperTilde(s))
}

func RuleFalsePlainSlash(s string) bool {
	return CountParts(plainSlash(s)) == len(Starts(s))
}

func RuleFalseMostly(s string) bool {
	return UnderMostly(s, upper(s))
}
`

const wrongCutTests = `package pay

func RuleFalseLate(s string) bool {
	return UnderLate(s, upper(s))
}

func RuleFalseBack(s string) bool {
	return UnderBack(s, upper(s))
}

func RuleFalsePast(s string) bool {
	return UnderPast(s, upper(s))
}
`

// Rules that give a text and a changed copy of it to functions that cut a text
// at the places that another function found.
func TestTwinRules(t *testing.T) {
	proveRules(t, twinSource, twinTests, 4)
}

// The same with one rare wrong case.
func TestWrongTwinRules(t *testing.T) {
	proveRules(t, twinSource, wrongTwinTests, 3)
}

func TestWrongCutRules(t *testing.T) {
	proveRules(t, twinSource, wrongCutTests, 3)
}
