// Package mutation exercises conditional updates to a single borrowed receiver.
package mutation

type Counter struct {
	N   uint64
	Tag uint16
}

func (c *Counter) Inc() uint64 {
	old := c.N
	c.N++
	return old
}

func (c *Counter) IncIf(enabled bool) uint64 {
	old := c.N
	if enabled {
		c.N++
	}
	return old
}

func (c *Counter) Adjust(up bool) (uint64, uint64) {
	old := c.N
	if up {
		c.N++
	} else {
		c.N--
	}
	return old, c.N
}

type Stats struct {
	Keys  int
	Depth int
	Bytes int
}

func (s *Stats) Accumulate(other Stats) {
	s.Keys += other.Keys
	if s.Depth < other.Depth {
		s.Depth = other.Depth
	}
	s.Bytes += other.Bytes
}

func (c *Counter) Alias(alias *Counter) {
	c.N++
	c.N += alias.N
}

func (c *Counter) SecondWriter(other *Counter) {
	c.N++
	other.N++
}
