package main

import "testing"

const rangeSource = `package pay

import "math"

var openEnd = []byte{0}

type order struct{ by, dir int }

type Query struct {
	from, to []byte
	order    *order
	limit    int
	names    bool
}

type Option func(*Query)

func Limit(n int) Option { return func(q *Query) { q.limit = n } }
func Names() Option      { return func(q *Query) { q.names = true } }
func Open() Option       { return func(q *Query) { q.to = openEnd } }
func Order(by, dir int) Option {
	return func(q *Query) {
		if by == 0 && dir == 1 {
			dir = 0
		}
		q.order = &order{by, dir}
	}
}

func (q *Query) apply(opts []Option) {
	for _, opt := range opts {
		opt(q)
	}
}

func In(key string, opts ...Option) Query {
	q := Query{from: []byte(key)}
	q.apply(opts)
	return q
}

func Join(section string, key []byte) []byte {
	out := make([]byte, len(section)+len(key))
	copy(out[copy(out, section):], key)
	return out
}

type item struct{ price int }

func Items(prices map[string]int) map[string]*item {
	all := make(map[string]*item)
	for key, price := range prices {
		all[key] = &item{price}
	}
	return all
}

func Least(items map[string]*item) int {
	least := math.MaxInt
	for _, i := range items {
		if i.price < least {
			least = i.price
		}
	}
	return least
}
`

const rangeTests = `package pay

import (
	"math"
	"strings"
)

func RuleKeepsOptions(key string, limit int, names bool) bool {
	opts := []Option{Limit(limit)}
	if names {
		opts = append(opts, Names())
	}
	q := In(key, opts...)
	return string(q.from) == key && q.limit == limit && q.names == names && q.to == nil && q.order == nil
}

func RuleOpenEnd(key string, n int) bool {
	q := In(key, Limit(n), Open())
	return len(q.to) == 1 && q.to[0] == 0 && q.limit == n
}

func RuleOrder(by, dir int) bool {
	q := In("a", Order(by, dir))
	return q.order.by == by && (q.order.dir == dir || by == 0 && dir == 1)
}

func RuleFalseOrder(by, dir int) bool {
	q := In("a", Order(by, dir))
	return q.order.by == by && q.order.dir == dir
}

func RuleJoins(section, key string) bool {
	return string(Join(section, []byte(key))) == section+key
}

func RuleStarts(section, key string) bool {
	return strings.HasPrefix(string(Join(section, []byte(key))), section)
}

func RuleFalseLonger(section, key string) bool { return len(Join(section, []byte(key))) > len(section) }

func RuleItemKeepsPrice(prices map[string]int, key string) bool {
	one := Items(prices)[key]
	price, ok := prices[key]
	return ok == (one != nil) && (one == nil || one.price == price)
}

func RuleFalseLeast(prices map[string]int) bool {
	return len(prices) == 0 || Least(Items(prices)) < math.MaxInt
}
`

// Rules about options that write to a struct, about a slice that two copies fill
// and about a map of pointers that a loop fills.
func TestRangeRules(t *testing.T) {
	proveRules(t, rangeSource, rangeTests, 9)
}
