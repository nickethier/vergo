package shop

import (
	"strconv"
	"strings"
)

func RuleVariableHasPrefix(prefix, key string) bool {
	s := NewRegistry()
	s.SetPrefix(prefix)
	return prefix == "" && s.Variable(key) == key || strings.HasPrefix(s.Variable(key), prefix+"_")
}

func RuleVariableEndsWithKey(prefix, key string) bool {
	s := NewRegistry()
	s.SetPrefix(prefix)
	return strings.HasSuffix(s.Variable(key), key)
}

func RuleLimitOfAnyNumber(n int, m int32, on bool) bool {
	a, b, c := NewRegistry(), NewRegistry(), NewRegistry()
	a.SetLimit(n)
	b.SetLimit(m)
	c.SetLimit(on)
	return a.limit == n && b.limit == int(m) && (c.limit == 1) == on
}

func RuleLimitOfText(n int) bool {
	s := NewRegistry()
	s.SetLimit(strconv.Itoa(n))
	return s.limit == n
}

func RuleGroupWrites(key string, first, last bool) bool {
	pick := func(write bool) Step {
		if write {
			return Write(key)
		}
		return Read(key)
	}
	return Group(pick(first), Group(pick(last))).Writes() == (first || last)
}
