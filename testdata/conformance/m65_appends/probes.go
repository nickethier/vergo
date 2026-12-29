// Package appends extends slices in structs and in arguments.
package appends

// Item is one line of a cart.
type Item struct {
	Name string
	N    int
}

// Cart collects items.
type Cart struct {
	Items []Item
	Notes []string
	Total int
}

// Add appends an item and counts it.
func (c *Cart) Add(it Item) {
	c.Items = append(c.Items, it)
	c.Total += it.N
}

// Note appends all notes in a loop.
func (c *Cart) Note(notes []string) {
	for _, n := range notes {
		c.Notes = append(c.Notes, n)
	}
}

// Count returns the number of items.
func (c *Cart) Count() int { return len(c.Items) }

// Start fills a new cart through its methods.
func Start(a, b Item) (int, string) {
	var c Cart
	c.Add(a)
	c.Add(b)
	return c.Count(), c.Items[1].Name
}

// AppendByte extends a buffer, like the Append functions in strconv.
func AppendByte(dst []byte, x byte) []byte { return append(dst, x) }

// Quoted appends s between quotes.
func Quoted(dst []byte, s string) []byte {
	dst = AppendByte(dst, '"')
	dst = append(dst, s...)
	return AppendByte(dst, '"')
}

// Shared extends A, which B shares. Only A gets the new element.
func Shared(n int) Pair {
	var p Pair
	p.push(n)
	p.join()
	p.push(n)
	return p
}

// Element extends a slice in an element of a slice.
func Element(cs []Cart) []string { return append(cs[0].Notes, "x") }
