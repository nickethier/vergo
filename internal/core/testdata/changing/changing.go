// Package changing has objects whose methods take a lock, write to a map in a
// field, or keep a struct or an error in a loop.
package changing

import (
	"errors"
	"fmt"
	"sync"
)

type Cache struct {
	mu    sync.Mutex
	items map[string]int
	max   int
}

func NewCache(max int) *Cache { return &Cache{items: map[string]int{}, max: max} }

func (c *Cache) Put(k string, v int) bool {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.items) >= c.max {
		return false
	}
	c.items[k] = v
	return true
}

func (c *Cache) Get(k string) (int, bool) {
	c.mu.Lock()
	defer c.mu.Unlock()
	v, ok := c.items[k]
	return v, ok
}

func (c *Cache) Inc(k string) int {
	c.mu.Lock()
	c.items[k]++
	n := c.items[k]
	c.mu.Unlock()
	return n
}

func (c *Cache) Drop(k string) { delete(c.items, k) }
func (c *Cache) Clear()        { clear(c.items) }
func (c *Cache) Reset()        { c.items = map[string]int{"new": 1} }
func (c *Cache) Forget()       { c.items = nil }

func key(n int) string {
	switch n {
	case 0:
		return ""
	case 1:
		return "a"
	}
	return "b"
}

func Stored(max, a, b, v int) (int, bool, int) {
	c := NewCache(max)
	c.Put(key(a), v)
	c.Put(key(b), v+1)
	got, ok := c.Get(key(a))
	return got, ok, len(c.items)
}

func Counted(a, b int) (int, int) {
	c := NewCache(0)
	c.Inc(key(a))
	c.Inc(key(b))
	last := c.Inc(key(a))
	return last, len(c.items)
}

// Nil writes to a nil map, which panics, unless something else happens first.
func Nil(k int, how uint8) (int, bool) {
	c := Cache{max: 5}
	switch how {
	case 0:
		c.Reset()
	case 1:
		c.Drop(key(k))
		c.Clear()
	case 2:
		c.items = make(map[string]int)
		c.Clear()
	case 3:
		c.max = 0
	}
	c.Put(key(k), 7)
	n, ok := c.Get("new")
	return n + len(c.items), ok
}

// Nilness asks for nil after each kind of change.
func Nilness(k int, how uint8) (bool, bool) {
	c := NewCache(1)
	was := c.items == nil
	c.Put(key(k), 1)
	switch how {
	case 0:
		c.Forget()
	case 1:
		c.Drop(key(k))
	case 2:
		c.Clear()
	case 3:
		c.Forget()
		c.Drop(key(k))
		c.Clear()
	}
	return was, c.items != nil
}

// Several writes to one map under a name of its own.
func Named(a, b, v int) (int, int) {
	c := NewCache(1)
	m := c.items
	m[key(a)] = v
	m[key(b)] += 2
	delete(m, "b")
	return c.items["a"], len(c.items)
}

type Set struct{ seen map[int]struct{} }

func (s *Set) Add(x int) bool {
	if s.seen == nil {
		s.seen = make(map[int]struct{})
	}
	if _, ok := s.seen[x]; ok {
		return false
	}
	s.seen[x] = struct{}{}
	return true
}

func Distinct(a, b, c int) (int, int) {
	var s Set
	n := 0
	for _, x := range []int{a, b, c, a} {
		if s.Add(x) {
			n++
		}
	}
	return n, len(s.seen)
}

type Row struct {
	Name string
	N    int
}

type Table struct {
	Stats Stats
	rows  map[string]Row
}

type Stats struct{ hits map[string]int }

func newTable() Table {
	t := Table{rows: map[string]Row{"a": {"first", 1}}}
	t.Stats.hits = map[string]int{}
	t.Stats.hits["a"] = 5
	return t
}

func (t *Table) Save(k string, r Row) {
	t.Stats.hits[k]++
	t.rows[k] = r
}

// Nested changes a map in a struct in a struct, which another function made.
func Nested(a, n int) (string, int, int) {
	t := newTable()
	t.Save(key(a), Row{"new", n})
	return t.rows["a"].Name, t.rows[key(a)].N, t.Stats.hits["a"]
}

// Replaced uses a struct after its map was replaced.
func Replaced(k, v int) (int, int) {
	c := NewCache(9)
	c.Put(key(k), v)
	*c = Cache{items: map[string]int{"b": 2}, max: 2}
	c.Put("a", 3)
	return len(c.items), c.items["b"]
}

type Counter struct {
	mu  sync.RWMutex
	n   int
	max int
}

func (c *Counter) Add(k int) bool {
	c.mu.Lock()
	defer c.mu.Unlock()
	if k > c.max-c.n {
		return false
	}
	c.n += k
	return true
}

func (c *Counter) Get() int {
	c.mu.RLock()
	defer c.mu.RUnlock()
	return c.n
}

func (c *Counter) Total(xs []int) int {
	for _, x := range xs {
		c.mu.Lock()
		if x < 0 {
			c.mu.Unlock()
			continue
		}
		c.n += x
		c.mu.Unlock()
	}
	return c.Get()
}

func Locked(max, a, b int) (bool, bool, int) {
	c := Counter{max: max}
	x := c.Add(a)
	return x, c.Add(b), c.Get()
}

func Totalled(a, b int) int {
	c := &Counter{n: 1}
	return c.Total([]int{a, b, a})
}

type Line struct {
	SKU string
	Qty int
}

type Order struct{ Lines []Line }

// Add keeps its argument, a struct, through a loop.
func (o *Order) Add(l Line) {
	for i := range o.Lines {
		if o.Lines[i].SKU == l.SKU {
			o.Lines[i].Qty += l.Qty
			return
		}
	}
	o.Lines = append(o.Lines, l)
}

func Ordered(a, b, n int) (int, int, string) {
	o := Order{Lines: []Line{{"a", 1}, {"b", 2}}}
	o.Add(Line{key(a), n})
	o.Add(Line{key(b), n + 1})
	last := o.Lines[len(o.Lines)-1]
	return len(o.Lines), last.Qty, last.SKU
}

var errOdd = errors.New("odd")

func check(n int) error {
	if n%2 != 0 {
		return fmt.Errorf("%d is odd", n)
	}
	return nil
}

// Last keeps the error of the last pass.
func Last(n, m int) bool {
	var err error
	for i := range n {
		if err = check(i + m); err == nil && i > 1 {
			return false
		}
	}
	return err != nil
}

// First keeps the first error.
func First(n, m int) (int, bool) {
	var first error
	sum := 0
	for i := 0; i < n; i++ {
		if i > m && first == nil {
			first = errOdd
		}
		if first == nil {
			sum += i
		}
	}
	return sum, first != nil
}
