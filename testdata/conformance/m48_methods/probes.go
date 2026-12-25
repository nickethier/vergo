package methods

import "errors"

// Set is a bit set over words. Its methods only read it.
type Set struct {
	words []uint64
	size  int
	name  string
	done  chan struct{}
}

func (s *Set) Name() string       { return s.name }
func (s *Set) Shape() (int, bool) { return s.size, len(s.words) == 0 }
func (s *Set) Words() []uint64    { return s.words }

func word(i int) int { return i >> 6 }

func (s *Set) check(i int) error {
	if i < 0 || i >= s.size {
		return errors.New("bit " + s.name + " out of range")
	}
	return nil
}

func (s *Set) Has(i int) bool {
	if s.check(i) != nil {
		return false
	}
	return s.words[word(i)]>>(uint(i)&63)&1 == 1
}

func (s *Set) Sum() uint64 {
	total := uint64(0)
	for _, w := range s.words {
		total += w
	}
	return total
}

// Matches calls a method on the same receiver in every iteration.
func (s *Set) Matches(n int) int {
	hits := 0
	for i := 0; i < n; i++ {
		if s.check(i) == nil {
			hits++
		}
	}
	return hits
}

// CountIn calls a method that can panic in every iteration.
func (s *Set) CountIn(n int) int {
	hits := 0
	for i := 0; i < n; i++ {
		if s.Has(i) {
			hits++
		}
	}
	return hits
}

// Counter changes its fields, directly and through its other methods.
type Counter struct {
	hits  [4]uint16
	total int
	label string
	done  chan struct{}
}

func (c *Counter) add(i int, n uint16) uint16 {
	c.hits[i] += n
	c.total++
	return c.hits[i]
}

// AddTwice writes total between two calls that also change it.
func (c *Counter) AddTwice(i int, n uint16) uint16 {
	c.add(i, n)
	c.total += 10
	return c.add(i, n)
}

func (c *Counter) Rename(label string) error {
	if label == "" {
		return errors.New("empty label")
	}
	c.label = label
	return nil
}

func (c *Counter) Reset() {
	for i := range c.hits {
		c.hits[i] = 0
	}
	c.total = 0
}

func (c *Counter) limit(max int) bool { return c.total >= max }
func (c *Counter) step()              { c.total++ }

// FillTo calls a reading and a writing method in every iteration.
func (c *Counter) FillTo(max int) int {
	steps := 0
	for !c.limit(max) {
		c.step()
		steps++
	}
	return steps
}

func (c *Counter) raise(n int) int { c.total += n; return n }
func (c Counter) value() int       { return c.total }

// Order reads total around calls that change it, where Go fixes the order:
// in other statements, before &&, and in the operands of the call itself. The
// label can stand beside a call, because the call never changes it.
func (c *Counter) Order(n int) (int, int) {
	before := c.total
	if c.total < n && c.raise(1) == n {
		return before, c.total
	}
	last := c.raise(c.total) + len(c.label)
	return last, c.total
}

// Load keeps its argument, and Mix also stores to an array that the argument
// may share.
func (s *Set) Load(words []uint64) { s.words, s.size = words, 64*len(words) }

func (c *Counter) Mix(window []uint16) uint16 {
	c.add(0, 5)
	return window[0]
}

func erase(window []uint64) {
	for i := range window {
		window[i] = 0
	}
}

func same(a, b *Set) bool { return a == b }

func (s *Set) Self() *Set        { return s }
func (s *Set) Equal(o *Set) bool { return s.size == o.size }
func (s *Set) Twin() bool        { return same(s, s) }
func (s *Set) Nil() bool         { return s == nil }
func (s *Set) Bound() int        { f := func() int { return s.size }; return f() }
func (s *Set) Boxed() bool       { return any(s) != nil }
func (s *Set) Address() bool     { p := &s.size; return *readable(p) }

func (s *Set) PokeAny(own bool) {
	words := s.words
	if own {
		words = nil
	}
	words[0] = 1
}

func readable(p *int) *bool { b := *p == 0; return &b }

func (c *Counter) Clear(window []uint64) { erase(window); c.total = 0 }
func (c *Counter) Other()                { var d Counter; d.step(); c.total = d.total }
func (c *Counter) Down()                 { c.total--; c.Down() }
func (c *Counter) Replace()              { *c = Counter{}; c.total = 1 }
func (c *Counter) Defer()                { defer c.step(); c.total = 5 }
func (c *Counter) Later()                { go c.step(); c.total = 5 }

// Go does not say whether these read total before or after raise changes it.
func (c *Counter) Plus() int        { return c.total + c.raise(1) }
func (c *Counter) Pair() (int, int) { return c.total, c.raise(1) }
func (c *Counter) Grow()            { c.total += c.raise(1) }
func (c *Counter) Alias() bool      { d := c; return d.total < c.raise(1) }
func (c *Counter) Nested() int      { return c.raise(c.total + c.raise(1)) }
func (c *Counter) Copied() int      { return c.raise(1) + c.value() }
