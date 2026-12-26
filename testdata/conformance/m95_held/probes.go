// Package held has methods that change elements of a slice that a struct holds.
package held

// Set is a set of small numbers, one bit for each.
type Set struct{ words []uint64 }

// NewSet returns an empty set for numbers below 64*n.
func NewSet(n int) *Set { return &Set{words: make([]uint64, n)} }

// Add puts i in the set.
func (s *Set) Add(i uint64) { s.words[i>>6] |= 1 << (i & 63) }

// Has reports whether i is in the set.
func (s *Set) Has(i uint64) bool { return s.words[i>>6]&(1<<(i&63)) != 0 }

// Pair returns the first word of a set with a and b.
func Pair(a, b uint64) uint64 {
	s := NewSet(1)
	s.Add(a & 63)
	s.Add(b & 63)
	return s.words[0]
}

// Item is a line of an order.
type Item struct {
	Name string
	Qty  int
}

// Cart is an order.
type Cart struct {
	Items   []Item
	Changes int
}

// SetQty changes the quantity of the item at i.
func (c *Cart) SetQty(i, qty int) {
	c.Items[i].Qty = max(qty, 0)
	c.Changes++
}

// Clear sets every quantity to zero.
func (c *Cart) Clear() {
	for i := range c.Items {
		c.Items[i].Qty = 0
	}
}

// Swap exchanges two items.
func (c *Cart) Swap(i, j int) { c.Items[i], c.Items[j] = c.Items[j], c.Items[i] }
