// Package changing has methods that change an object: they take its lock and
// write to a map in one of its fields.
package changing

import "sync"

type Cache struct {
	mu    sync.Mutex
	items map[string]int
	max   int
}

// Put adds an entry unless the cache is full.
func (c *Cache) Put(k string, v int) bool {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.items) >= c.max {
		return false
	}
	c.items[k] = v
	return true
}

// Drop removes an entry.
func (c *Cache) Drop(k string) { delete(c.items, k) }

type Counter struct {
	mu sync.Mutex
	n  int
}

// Take removes k from the counter if it has that much.
func (c *Counter) Take(k int) bool {
	c.mu.Lock()
	defer c.mu.Unlock()
	if k < 0 || k > c.n {
		return false
	}
	c.n -= k
	return true
}
