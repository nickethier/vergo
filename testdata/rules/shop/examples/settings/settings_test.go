package settings

import (
	"strconv"
	"strings"
	"unicode/utf8"
)

func hasEmptyPart(s string) bool {
	for p := range strings.SplitSeq(s, ".") {
		if p == "" {
			return true
		}
	}
	return false
}
func RuleSplitSeq(s string) bool {
	return !hasEmptyPart(s) || strings.Contains(s, "..") || s == "" || s[0] == '.' || s[len(s)-1] == '.'
}

type Opt func(*cfg)
type cfg struct{ port uint }

func withPort(p uint) Opt {
	return func(c *cfg) {
		if p == 0 || p > 65535 {
			p = 8080
		}
		c.port = p
	}
}
func makeCfg(opts ...Opt) cfg {
	c := cfg{port: 8080}
	for _, o := range opts {
		o(&c)
	}
	return c
}
func RuleClosureMut(p uint) bool { c := makeCfg(withPort(p)); return c.port >= 1 && c.port <= 65535 }

func isFlagOn(v string) bool {
	if v == "" || strings.EqualFold(v, "false") {
		return false
	}
	n, err := strconv.Atoi(v)
	return err != nil || n != 0
}
func hostMode(m map[string]string) int {
	if isFlagOn(m["DEV"]) || strings.EqualFold(m["ENV"], "dev") {
		return 1
	}
	if isFlagOn(m["CI"]) || m["BUILD"] != "" {
		return 2
	}
	return 0
}
func RuleMapPrecedence(m map[string]string) bool {
	if isFlagOn(m["DEV"]) || strings.EqualFold(m["ENV"], "dev") {
		return hostMode(m) == 1
	}
	return true
}
func RuleAtoiItoa(v string, n int) bool {
	if (v == "" || strings.EqualFold(v, "false") || v == "0") && isFlagOn(v) {
		return false
	}
	return n == 0 || isFlagOn(strconv.Itoa(n))
}

func validToken(s string, maxLen int) bool { return s != "" && len(s) <= maxLen && utf8.ValidString(s) }
func RuleUTF8Valid(s string, n int) bool {
	ok := validToken(s, n)
	return !(n <= 0 && ok) && ok == (s != "" && len(s) <= n && utf8.ValidString(s))
}
func clipUTF8(s string, maxBytes int) string {
	if maxBytes <= 0 {
		return ""
	}
	if len(s) > maxBytes {
		s = s[:maxBytes]
	}
	out := strings.ToValidUTF8(s, "?")
	for len(out) > maxBytes {
		_, sz := utf8.DecodeLastRuneInString(out)
		out = out[:len(out)-sz]
	}
	return out
}
func RuleUTF8Clip(s string, n int) bool {
	got := clipUTF8(s, n)
	if !utf8.ValidString(got) {
		return false
	}
	if n <= 0 {
		return got == ""
	}
	return len(got) <= n
}
