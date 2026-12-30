package shop

import (
	"math"
	"strings"
)

func RuleRangeKeepsOptions(key string, limit int, names bool) bool {
	opts := []RangeOption{RangeLimit(limit)}
	if names {
		opts = append(opts, RangeNames())
	}
	f := InRange(key, opts...)
	return string(f.from) == key && f.limit == limit && f.names == names && f.to == nil && f.order == nil
}

func RuleRangePrefixHasLimit(key string) bool { return InRange(key, RangePrefix()).limit == 100 }

func RuleRangeLimitWins(key string, n int) bool {
	return InRange(key, RangeLimit(n), RangePrefix()).limit == n
}

func RuleRangeAllIsOpen(n int) bool {
	f := InRange("", RangeLimit(n), RangePrefix())
	return len(f.to) == 1 && f.to[0] == 0
}

func RuleRangePrefixEndsLater(key string) bool {
	f := InRange(key, RangePrefix())
	return string(f.to) == "\x00" || key < string(f.to)
}

// A prefix of bytes 0xff has no end.
func RuleRangePrefixEnds(key string) bool {
	return key == "" || string(InRange(key, RangePrefix()).to) != "\x00"
}

func RuleRangeKnownOrder(by, dir int) bool {
	return InRange("a", RangeOrder(by, dir)).Known() == (dir >= 0 && dir <= 2)
}

// An order by key that goes up is no order.
func RuleRangeKeepsOrder(by, dir int) bool {
	f := InRange("a", RangeOrder(by, dir))
	return f.order.by == by && f.order.dir == dir
}

func RuleRangeOrderAlone(key string, by, dir int) bool {
	f := InRange(key, RangeOrder(by, dir))
	return f.order.by == by && !f.prefix && f.limit == 0
}

func RuleSectionKeyJoins(section, key string) bool {
	return string(SectionKey(section, []byte(key))) == section+key
}

func RuleSectionKeyStarts(section, key string) bool {
	return strings.HasPrefix(string(SectionKey(section, []byte(key))), section)
}

// The key can be empty.
func RuleSectionKeyLonger(section, key string) bool {
	return len(SectionKey(section, []byte(key))) > len(section)
}

func RuleCollectKeepsPrice(prices map[string]int, key string) bool {
	one := collect(prices)[key]
	price, ok := prices[key]
	return ok == (one != nil) && (one == nil || one.price == price && one.at.shelf == len(key))
}

func RuleLeastPriceNotAbove(prices map[string]int, key string) bool {
	price, ok := prices[key]
	return !ok || LeastPrice(prices) <= price
}

// A price can be the highest number.
func RuleLeastPriceShowsEmpty(prices map[string]int) bool {
	return len(prices) == 0 || LeastPrice(prices) < math.MaxInt
}
