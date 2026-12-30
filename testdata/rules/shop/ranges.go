package shop

import "math"

// openEnd is the end of a range that has no last key.
var openEnd = []byte{0}

type rangeOrder struct{ by, dir int }

// A RangeQuery asks the catalog for the articles in a range of keys.
type RangeQuery struct {
	from, to []byte
	order    *rangeOrder
	limit    int
	names    bool
	prefix   bool
}

// A RangeOption changes what a RangeQuery asks for.
type RangeOption func(*RangeQuery)

func newQuery() *RangeQuery { return &RangeQuery{from: []byte("")} }

// afterPrefix returns the first key after all keys with the prefix.
func afterPrefix(prefix []byte) []byte {
	end := make([]byte, len(prefix))
	copy(end, prefix)
	for i := len(end) - 1; i >= 0; i-- {
		if end[i] < 0xff {
			end[i]++
			return end[:i+1]
		}
	}
	return openEnd
}

// RangeLimit asks for at most n articles.
func RangeLimit(n int) RangeOption { return func(f *RangeQuery) { f.limit = n } }

// RangeNames asks for the names alone.
func RangeNames() RangeOption { return func(f *RangeQuery) { f.names = true } }

// RangePrefix asks for all articles whose keys start with the key.
func RangePrefix() RangeOption {
	return func(f *RangeQuery) {
		f.prefix = true
		if len(f.from) == 0 {
			f.to = openEnd
			return
		}
		f.to = afterPrefix(f.from)
	}
}

// RangeOrder sorts the articles. The catalog has them sorted by key already.
func RangeOrder(by, dir int) RangeOption {
	return func(f *RangeQuery) {
		if by == 0 && dir == 1 {
			dir = 0
		}
		f.order = &rangeOrder{by, dir}
	}
}

func asksPrefix(opts []RangeOption) bool {
	f := newQuery()
	for _, opt := range opts {
		opt(f)
	}
	return f.prefix
}

func (f *RangeQuery) apply(opts []RangeOption) {
	for _, opt := range opts {
		opt(f)
	}
}

// InRange describes a search. A search for a prefix has a limit.
func InRange(key string, opts ...RangeOption) RangeQuery {
	f := RangeQuery{from: []byte(key)}
	if asksPrefix(opts) {
		f.limit = 100
	}
	f.apply(opts)
	return f
}

// Known reports whether the catalog knows the order.
func (f RangeQuery) Known() bool {
	return f.order == nil || f.order.dir >= 0 && f.order.dir <= 2
}

// SectionKey puts a key in a section of the catalog.
func SectionKey(section string, key []byte) []byte {
	out := make([]byte, len(section)+len(key))
	copy(out[copy(out, section):], key)
	return out
}

type found struct {
	at    *foundPlace
	price int
}

type foundPlace struct{ shelf int }

type findings map[string]*found

func collect(prices map[string]int) findings {
	all := make(findings)
	for key, price := range prices {
		all[key] = &found{at: &foundPlace{shelf: len(key)}, price: price}
	}
	return all
}

// Cheapest returns the lowest price.
func (f findings) Cheapest() int {
	least := math.MaxInt
	for _, one := range f {
		if one.price < least {
			least = one.price
		}
	}
	return least
}

// LeastPrice returns the lowest of the prices.
func LeastPrice(prices map[string]int) int { return collect(prices).Cheapest() }
