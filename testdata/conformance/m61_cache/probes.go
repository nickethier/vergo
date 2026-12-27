package cache

import (
	"errors"
	"sync"
)

type sizer interface{ size() int }

type fixed struct{}

func (fixed) size() int { return 1 }

type settings struct {
	limit int64
	tags  map[string]string
}

// Cache has fields that Vergo cannot model beside those that it can.
type Cache struct {
	mu      sync.Mutex
	max     int64
	used    int64
	items   map[string]int64
	onEvict func(int64)
	wake    chan struct{}
	sizer   sizer
	peer    *sync.Mutex
	conf    settings
}

func (c *Cache) Add(n int64) bool {
	if n < 0 || n > c.max-c.used {
		return false
	}
	c.used += n
	return true
}

func ignore(int64) {}

// New sets every field that a constructor usually has to.
func New(max int64) *Cache {
	return &Cache{
		max:     max,
		items:   make(map[string]int64, 8),
		onEvict: ignore,
		wake:    make(chan struct{}, 1),
		sizer:   fixed{},
		peer:    &sync.Mutex{},
		conf:    settings{limit: max, tags: map[string]string{}},
	}
}

// Open sets the fields one by one, and can fail.
func Open(max int64) (*Cache, error) {
	if max <= 0 {
		return nil, errors.New("no room")
	}
	c := new(Cache)
	c.items = map[string]int64{}
	c.max = max
	c.onEvict = func(int64) {}
	c.conf.tags = nil
	return c, nil
}

// Fits is a rule about a cache that Open made.
func Fits(max, a, b int64) bool {
	c, err := Open(max)
	if err != nil {
		return max <= 0
	}
	c.Add(a)
	c.Add(b)
	return 0 <= c.used && c.used <= c.max
}

// Reset gives a new cache a second map and keeps what it holds.
func Reset(max, n int64) (int64, bool) {
	c := New(max)
	ok := c.Add(n)
	c.items = make(map[string]int64)
	c.onEvict = nil
	return c.used, ok
}

// Apart makes two caches. Each has its own fields.
func Apart(n int64) (int64, int64) {
	a, b := New(10), New(20)
	a.Add(n)
	b.conf.tags = map[string]string{}
	return a.used, b.used + b.conf.limit
}

// Local makes a cache that never leaves the function.
func Local(max, n int64) bool {
	c := Cache{max: max, items: map[string]int64{}}
	return c.Add(n)
}

// The remaining functions do more with the fields than skipping them allows.
// Some are in the model since milestone 79, which has maps in structs, or since
// milestone 115, which lets code store anything in a skipped field.

func Filled(max int64) *Cache { m := map[string]int64{"a": 1}; return &Cache{max: max, items: m} }
func Kept(max int64) *Cache {
	m := map[string]int64{}
	c := &Cache{items: m}
	m["a"] = max
	return c
}
func Given(m map[string]int64) *Cache     { return &Cache{items: m} }
func Sized(max int64) *Cache              { return &Cache{wake: make(chan struct{}, max)} }
func Reserved(max int64) *Cache           { return &Cache{items: make(map[string]int64, max)} }
func Huge() *Cache                        { return &Cache{wake: make(chan struct{}, 1<<20)} }
func Captured(max int64) *Cache           { return &Cache{onEvict: func(n int64) { max += n }} }
func Made() *Cache                        { return &Cache{items: items()} }
func items() map[string]int64             { return nil }
func Read(max int64) int                  { return len(New(max).items) }
func Compared(max int64) bool             { return New(max).items == nil }
func Shared() (*Cache, *Cache)            { m := map[string]int64{}; return &Cache{items: m}, &Cache{items: m} }
func Moved(max int64) *Cache              { a, b := New(max), New(max); a.items = b.items; return a }
func Value(max int64) Cache               { return Cache{max: max} }
func Copy(max int64) settings             { return New(max).conf }
func Early(max int64) *Cache              { c, _ := Open(max); c.items = nil; return c }
func (c *Cache) Clear()                   { c.items = nil }
func Cleared(max int64) int64             { c := New(max); c.Clear(); return c.used }
func Emptied(c *Cache)                    { c.items = nil }
func Address(max int64) *map[string]int64 { return &New(max).items }
