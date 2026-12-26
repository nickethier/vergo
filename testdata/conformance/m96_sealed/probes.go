// Package sealed has method calls on interfaces that no other package can
// implement.
package sealed

// shape has an unexported method, and all types with this method are unexported.
type shape interface {
	Area() int64
	Name() string
	isShape()
}

// marker gives its method to the structs that embed it.
type marker struct{}

func (marker) isShape() {}

type square struct {
	marker
	Side int64
}

func (s square) Area() int64  { return s.Side * s.Side }
func (s square) Name() string { return "square" }

type rect struct {
	marker
	W, H  int64
	Label string
}

func (r *rect) Area() int64  { return r.W * r.H }
func (r *rect) Name() string { return "rect " + r.Label }

// dot never looks at its receiver, which can be nil.
type dot struct{ marker }

func (*dot) Area() int64  { return 0 }
func (*dot) Name() string { return "dot" }

// Area panics for a nil interface, a nil *square and a nil *rect.
func Area(s shape) int64 { return s.Area() }

func Name(s shape) string { return s.Name() }

func AreaOr(s shape, other int64) int64 {
	if s == nil {
		return other
	}
	return s.Area()
}

// Tag needs no default case. A square behind a pointer comes to the end.
func Tag(s shape) int {
	switch s.(type) {
	case nil:
		return 0
	case square:
		return 1
	case *rect:
		return 2
	case *dot:
		return 3
	case *square:
		return 4
	}
	panic("unreachable")
}

// Wide calls the method where three types are left.
func Wide(s shape) int64 {
	if r, ok := s.(*rect); ok {
		if r == nil {
			return -1
		}
		return r.W
	}
	return s.Area()
}

func Larger(a, b shape) bool { return a.Area() > b.Area() }

type part struct {
	Count int64
	body  shape
}

func (p part) Cost() int64 { return p.Count * p.body.Area() }

func Total(list []shape) int64 {
	var sum int64
	for _, s := range list {
		sum += s.Area()
	}
	return sum
}

// Largest calls the method twice for some elements.
func Largest(list []shape) (best int64) {
	for _, s := range list {
		if s != nil && s.Area() > best {
			best = s.Area()
		}
	}
	return best
}

func NewSquare(side int64) shape { return square{Side: side} }

// Four calls the method on a value whose type is known.
func Four() int64 { return Area(NewSquare(2)) }
