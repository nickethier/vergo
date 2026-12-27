package changing

// Vergo rejects everything in this file. native_test.go shows why a model in
// which each field holds its own map would be wrong.

func Shared(k string) int {
	c, d := Cache{items: map[string]int{}}, Cache{}
	d.items = c.items
	d.items[k] = 1
	return len(c.items)
}

func Given(c *Cache, m map[string]int) int {
	c.items["a"] = 1
	return len(m)
}

func Copied(k string) int {
	c := Cache{items: map[string]int{}}
	d := c
	d.items[k] = 1
	return len(c.items)
}

func (c Cache) Value(k string) { c.items[k] = 1 }

func ByValue(k string) int {
	c := Cache{items: map[string]int{}}
	c.Value(k)
	return len(c.items)
}

func Kept(k string) int {
	c := Cache{items: map[string]int{}}
	m := c.items
	c.items = map[string]int{}
	c.items[k] = 1
	return len(m)
}

func After(k string) int {
	m := map[string]int{}
	c := Cache{items: m}
	c.items[k] = 1
	return len(m)
}

func InBoth(k string) int {
	m := map[string]int{}
	c, d := Cache{items: m}, Cache{items: m}
	c.items[k] = 1
	return len(d.items)
}

type Pair struct{ a, b map[string]int }

func (p *Pair) Both(k string) int {
	p.a[k] = 1
	return len(p.b)
}

func (p *Pair) Swap(k string) {
	p.a, p.b = p.b, p.a
	p.a[k] = 1
}

func Captured(k string) int {
	c := Cache{items: map[string]int{}}
	m := c.items
	add := func() { c.items[k] = 1 }
	add()
	return len(m)
}

var global = Cache{items: map[string]int{}}

func Global(k string) int {
	c := Cache{items: global.items}
	c.items[k] = 1
	return len(global.items)
}

func Old(k string) (int, int) {
	c := Cache{items: map[string]int{}, max: 1}
	m := c.items
	c.Put(k, 1)
	return len(m), len(c.items)
}

func (c *Cache) grow(k string) int {
	c.items[k] = 1
	return 1
}

// Unordered depends on an order that Go leaves open.
func Unordered(c *Cache, k string) int { return len(c.items) + c.grow(k) }

func Ranged(c *Cache) int {
	last := 0
	for _, v := range c.items {
		last = v
	}
	c.items["a"] = last
	return last
}

func InSlice(k string) int {
	c := Cache{items: map[string]int{}}
	cs := []Cache{c, c}
	cs[0].items[k] = 1
	return len(cs[1].items)
}

func Phi(k string, b bool) int {
	c, d := Cache{items: map[string]int{}}, Cache{items: map[string]int{}}
	m := c.items
	if b {
		m = d.items
	}
	m[k] = 1
	return len(d.items)
}

func (c *Counter) Get() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.n
}

func (c *Counter) Twice() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.Get()
}

func (c *Counter) Stays(b bool) int {
	c.mu.Lock()
	if b {
		return 0
	}
	c.mu.Unlock()
	return c.n
}

func (c *Counter) NotHeld() { c.mu.Unlock() }

func (c *Counter) Move(d *Counter) {
	c.mu.Lock()
	defer c.mu.Unlock()
	d.mu.Lock()
	defer d.mu.Unlock()
	c.n, d.n = 0, c.n
}

func (c *Counter) Copy() int {
	c.mu.Lock()
	d := *c
	c.mu.Unlock()
	return d.Get()
}

func (c *Counter) with(f func() int) int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return f()
}

func (c *Counter) InCall() int { return c.with(c.Get) }

// Go does not order the read against the call that writes the same entry.
func BesideCall(x int) (int, bool) {
	c := Cache{items: map[string]int{"a": 1}, max: 5}
	m := c.items
	return m["a"], c.Put("a", x)
}
