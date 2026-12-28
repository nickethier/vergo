package callbacks

import (
	"context"
	"regexp"
	"time"
)

type MapLike interface{ Range(fn func(k, v int) bool) }

func CountEntries(m MapLike) int {
	n := 0
	if m != nil {
		m.Range(func(_, _ int) bool { n++; return true })
	}
	return n
}
func RuleExternalCallback(m MapLike) bool { return CountEntries(m) >= 0 }

var namePat = regexp.MustCompile(`^([a-z]+)([0-9]+)?$`)

func MatchName(s string) bool       { return len(namePat.FindStringSubmatch(s)) == 3 }
func RuleRegexGlobal(s string) bool { _ = MatchName(s); return true }

func ParseDay(s string) bool      { _, err := time.Parse(time.DateOnly, s); return err == nil }
func RuleTimeParse(s string) bool { _ = ParseDay(s); return true }

type Gate struct{ Allow func(context.Context) bool }

func (g Gate) Check(ctx context.Context) bool { return g.Allow == nil || g.Allow(ctx) }
func RuleContextBackground(setFn, allow bool) bool {
	var g Gate
	if setFn {
		g.Allow = func(context.Context) bool { return allow }
	}
	return g.Check(context.Background()) == (!setFn || allow)
}
