// Package appends extends slices that it gets from somewhere else.
package appends

type Item struct {
	Name string
	N    int
}

type Cart struct {
	Items []Item
	Names []string
	Flags []bool
	Sizes []int
	N     int
}

func (c *Cart) Add(it Item)      { c.Items = append(c.Items, it) }
func (c *Cart) Name(s string)    { c.Names = append(c.Names, s); c.N++ }
func (c *Cart) Count() int       { return len(c.Items) + len(c.Names) }
func (c *Cart) Reset()           { c.Items, c.Names = nil, []string{"first"} }
func (c *Cart) Skip()            { c.Items = c.Items[1:] }
func (c *Cart) Twice(s string)   { c.Name(s); c.Name(s + "!") }
func (c *Cart) Make(n int)       { c.Sizes = make([]int, n); c.Flags = append(c.Flags, n > 1) }
func (c *Cart) Size(n int) int   { c.Sizes = append(c.Sizes, n); return len(c.Sizes) }
func (c *Cart) Share()           { c.Names = append([]string{}, c.Names...) }
func (c Cart) With(n int) Cart   { c.Sizes = append(c.Sizes, n); return c }
func (c Cart) Has(s string) bool { return len(c.Names) > 0 && c.Names[0] == s }
func (c *Cart) All(xs []string) {
	for _, x := range xs {
		c.Names = append(c.Names, x)
	}
}

func Added(c Cart, it Item) Cart { c.Add(it); return c }

func AddedTwice(c Cart, s string) (Cart, int) {
	c.Twice(s)
	c.Add(Item{Name: s})
	return c, c.Count()
}

func FromZero(s string, n int) (int, bool) {
	var c Cart
	c.Name(s)
	c.Size(n)
	c.Name("b")
	last := c.Size(1)
	return c.Count() + last, c.Has(s)
}

func Cleared(c Cart, s string) Cart { c.Reset(); c.Name(s); return c }
func Skipped(c Cart) Cart           { c.Skip(); return c }
func Made(c Cart, n int) Cart       { c.Make(n); return c }
func Copied(c Cart, s string) Cart  { c.Share(); c.Name(s); return c }
func WithTwo(c Cart, n int) Cart    { return c.With(n).With(n + 1) }

// Separate extends two fields of two copies.
func Separate(c Cart, s string, n int) (Cart, Cart) {
	d := c
	c.Name(s)
	d.Size(n)
	return c, d
}

func Field(c Cart) (string, int) {
	if len(c.Items) == 0 {
		return "", len(c.Flags)
	}
	last := c.Items[len(c.Items)-1]
	return last.Name, last.N
}

func AppendByte(dst []byte, x byte) []byte { return append(dst, x) }

func AppendDoubled(dst, xs []int) []int {
	for _, x := range xs {
		dst = append(dst, 2*x)
	}
	return dst
}

func Maybe(dst []int, yes bool) []int {
	if yes {
		return append(dst, 1)
	}
	return dst
}

func Quoted(dst []byte, s string) []byte {
	dst = AppendByte(dst, '"')
	dst = append(dst, s...)
	return append(dst, '"')
}

func MaybeTwice(dst []int, a, b bool) []int { return append(Maybe(Maybe(dst, a), b), 2) }
func Pushed(xs []Item, n int) []Item        { return append(xs, Item{N: n}, Item{Name: "z"}) }
func Itself(xs []int) []int                 { return append(xs, xs...) }
