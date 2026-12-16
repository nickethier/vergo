package pointers

type Cell struct{ N uint64 }
type Link struct{ Target *Cell }

func Select(a, b, c *Cell, first, second bool) uint64 {
	p := c
	if first {
		p = a
	} else if second {
		p = b
	}
	var link Link
	link.Target = p
	if link.Target == nil {
		link.Target = &Cell{N: 7}
	}
	q := link.Target
	q.N++
	return q.N
}

var saved *Cell

func Escape(a, b, c *Cell)     { saved = a }
func Fault(a, b, c *Cell)      { a.N++; b.N++ }
func Leak(a, b, c *Cell) *Cell { return b }
