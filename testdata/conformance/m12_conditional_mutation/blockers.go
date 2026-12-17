package mutation

var escaped *uint64

func (c *Counter) Escape() {
	c.N++
	escaped = &c.N
}

func (c *Counter) Loop(n int) {
	for i := 0; i < n; i++ {
		c.N++
	}
}

func (c *Counter) Divide(d uint64) {
	c.N++
	c.N /= d
}

func (c *Counter) Shift(n int) {
	c.N++
	c.N <<= n
}
