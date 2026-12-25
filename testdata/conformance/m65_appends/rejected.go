package appends

// Forks appends twice to its argument.
func Forks(dst []int) ([]int, []int) { return append(dst, 1), append(dst, 2) }

// Calls appends twice to its argument through calls.
func Calls(dst []byte) ([]byte, []byte) { return AppendByte(dst, 1), AppendByte(dst, 2) }

func same(xs []int) []int { return xs }

// Mixed appends to its argument under two names.
func Mixed(dst []int) ([]int, []int) { return append(same(dst), 1), append(dst, 2) }

func maybe(dst []int, yes bool) []int {
	if yes {
		return append(dst, 1)
	}
	return dst
}

// Returned appends after a call that may have done the same.
func Returned(dst []int, yes bool) ([]int, []int) { return maybe(dst, yes), append(dst, 2) }

// Copies extends both copies of a struct, which share the memory of Items.
func Copies(a, b Item) (Item, Item) {
	var c Cart
	c.Add(a)
	d := c
	c.Add(a)
	d.Add(b)
	return c.Items[1], d.Items[1]
}

// With returns a copy with one more note.
func (c Cart) With(note string) Cart {
	c.Notes = append(c.Notes, note)
	return c
}

// Values makes two copies that both extend Notes.
func Values(c Cart) (Cart, Cart) { return c.With("a"), c.With("b") }

// Pair keeps two slices.
type Pair struct{ A, B []int }

func (p *Pair) join()      { p.B = p.A }
func (p *Pair) push(n int) { p.A = append(p.A, n) }

// Shared extends A, which B may share.
func Shared(n int) Pair {
	var p Pair
	p.push(n)
	p.join()
	p.push(n)
	return p
}

// Element extends a slice in an element of a slice.
func Element(cs []Cart) []string { return append(cs[0].Notes, "x") }

// Written changes an element that its caller can see.
func Written(dst []int) []int {
	dst = append(dst, 1)
	dst[0] = 3
	return dst
}

// Buffer may keep part of its own array in data.
type Buffer struct {
	small [4]byte
	data  []byte
}

// Push may write small.
func (b *Buffer) Push(x byte) { b.data = append(b.data, x) }

// Move changes an item that xs may contain.
func (i *Item) Move(xs []Item) int {
	i.N++
	return xs[0].N
}
