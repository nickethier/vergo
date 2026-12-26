package main

import "testing"

const pieceSource = `package pay

func Lines(xs []string) string {
	var b []byte
	for _, x := range xs {
		b = append(b, x...)
		b = append(b, ';')
	}
	return string(b)
}

func Join(xs []string, sep string) string {
	s := ""
	for i, x := range xs {
		if i > 0 {
			s += sep
		}
		s += x
	}
	return s
}

func List(xs []string) string {
	s := "["
	for _, x := range xs {
		s += x + ","
	}
	return s + "]"
}

func Upper(s string) string {
	var b []byte
	for i := 0; i < len(s); i++ {
		c := s[i]
		if 'a' <= c && c <= 'z' {
			c -= 32
		}
		b = append(b, c)
	}
	return string(b)
}

func Slug(s string) string {
	var b []byte
	for i := 0; i < len(s); i++ {
		c := s[i]
		if 'A' <= c && c <= 'Z' {
			b = append(b, c+32)
		} else if c == ' ' {
			b = append(b, '-', '-')
		} else if c != '/' {
			b = append(b, c)
		}
	}
	return string(b)
}

func Hex(s string) string {
	var b []byte
	for i := 0; i < len(s); i++ {
		b = append(b, "0123456789abcdef"[s[i]>>4], "0123456789abcdef"[s[i]&15])
	}
	return string(b)
}

func Fields(s string) []string {
	var out []string
	start := -1
	for i, r := range s {
		if r == ' ' {
			if start >= 0 {
				out = append(out, s[start:i])
				start = -1
			}
		} else if start < 0 {
			start = i
		}
	}
	if start >= 0 {
		out = append(out, s[start:])
	}
	return out
}

func Count(s string) int {
	n := 0
	for range s {
		n++
	}
	return n
}

func Runes(s string) []rune {
	var out []rune
	for _, r := range s {
		out = append(out, r)
	}
	return out
}

func Dashes(n int) string {
	var b []byte
	for i := 0; i < n; i++ {
		b = append(b, '-')
	}
	return string(b)
}

func Repeat(s string, n int) string {
	out := ""
	for i := 0; i < n; i++ {
		out += s
	}
	return out
}
`

const pieceEndTests = `package pay

import "strings"

// Most is more than any computer can hold, but len still counts it.
const Most = 1 << 56

func RuleLinesEnd(xs []string) bool {
	l := Lines(xs)
	return len(xs) == 0 || len(l) > Most || strings.HasSuffix(l, ";")
}
func RuleLinesLast(xs []string) bool {
	l := Lines(xs)
	return l == "" || len(l) > Most || l[len(l)-1] == ';'
}
func RuleLinesStart(xs []string) bool { return len(xs) == 0 || strings.HasPrefix(Lines(xs), xs[0]) }
func RuleJoinStart(xs []string, sep string) bool { return len(xs) == 0 || strings.HasPrefix(Join(xs, sep), xs[0]) }
func RuleListStart(xs []string) bool { return strings.HasPrefix(List(xs), "[") }
func RuleListFirst(xs []string) bool { return List(xs)[0] == '[' }
func RuleListEnd(xs []string) bool { l := List(xs); return len(l) > Most || strings.HasSuffix(l, "]") }
func RuleDashesEnd(n int) bool { return n <= 0 || strings.HasSuffix(Dashes(n), "-") }

// In the model a list of strings can make a text that is too long for len.
func RuleFalseLinesTooLong(xs []string) bool { return len(xs) == 0 || strings.HasSuffix(Lines(xs), ";") }
func RuleFalseLinesEnd(xs []string) bool { l := Lines(xs); return len(l) > Most || strings.HasSuffix(l, ";") }
func RuleFalseLinesSecond(xs []string) bool { return len(xs) < 2 || strings.HasPrefix(Lines(xs), xs[1]) }
func RuleFalseLinesStart(xs []string) bool { return len(xs) == 0 || strings.HasPrefix(Lines(xs), xs[0]+";;") }
func RuleFalseJoinStart(xs []string, sep string) bool { return len(xs) == 0 || strings.HasPrefix(Join(xs, sep), xs[0]+sep) }
func RuleFalseListEnd(xs []string) bool { l := List(xs); return len(l) > Most || strings.HasSuffix(l, ",]") }
func RuleFalseDashesEnd(n int) bool { return strings.HasSuffix(Dashes(n), "-") }
`

const pieceByteTests = `package pay

import "strings"

func RuleUpper(s string) bool {
	u := Upper(s)
	for i := 0; i < len(u); i++ {
		if 'a' <= u[i] && u[i] <= 'z' {
			return false
		}
	}
	return true
}
func RuleUpperNoA(s string) bool { return !strings.Contains(Upper(s), "a") }
func RuleUpperIndex(s string) bool { return strings.IndexByte(Upper(s), 'z') < 0 }
func RuleSlugSpace(s string) bool { return !strings.Contains(Slug(s), " ") }
func RuleSlugSlash(s string) bool { return strings.IndexByte(Slug(s), '/') == -1 }
func RuleHexSpace(s string) bool { return !strings.Contains(Hex(s), " ") }
func RuleHexG(s string) bool { return !strings.Contains(Hex(s), "g") }

func RuleFalseUpper(s string) bool { return !strings.Contains(Upper(s), "A") }
func RuleFalseSlug(s string) bool { return !strings.Contains(Slug(s), "-") }
func RuleFalseSlugUnderscore(s string) bool { return !strings.Contains(Slug(s), "_") }
func RuleFalseHex(s string) bool { return !strings.Contains(Hex(s), "f") }
`

const pieceListTests = `package pay

func RuleFields(s string) bool {
	for _, f := range Fields(s) {
		if f == "" {
			return false
		}
	}
	return true
}
func RuleCount(s string) bool { return Count(s) <= len(s) }
func RuleCountEmpty(s string) bool { return s == "" || Count(s) > 0 }
func RuleRunes(s string) bool { return len(Runes(s)) == Count(s) }
func RuleRepeat(s string, n int) bool {
	return n < 0 || n > 100 || len(s) > 100 || len(Repeat(s, n)) == n*len(s)
}

func RuleDashes(n int) bool { return n < 0 || len(Dashes(n)) == n }

func RuleFalseFields(s string) bool {
	for _, f := range Fields(s) {
		if len(f) == 1 {
			return false
		}
	}
	return true
}
func RuleFalseCount(s string) bool { return Count(s) < len(s) }
func RuleFalseCountAll(s string) bool { return Count(s) == len(s) }
func RuleFalseRunes(s string) bool { return len(Runes(s)) == len(s) }
func RuleFalseDashes(n int) bool { return len(Dashes(n)) == n }
func RuleFalseRepeat(s string, n int) bool {
	return n < 0 || n > 100 || len(s) > 100 || len(Repeat(s, n)) == n+len(s)
}
`

// These loops build a text piece by piece. The first and the last piece say how it starts and ends.
func TestBuiltEndRules(t *testing.T) {
	proveRules(t, pieceSource, pieceEndTests, 15)
}

// The conditions around append say which bytes a text can have.
func TestBuiltByteRules(t *testing.T) {
	proveRules(t, pieceSource, pieceByteTests, 11)
}

func TestBuiltListRules(t *testing.T) {
	proveRules(t, pieceSource, pieceListTests, 12)
}
