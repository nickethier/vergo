// Package named has methods that change a slice, a number or a string through a
// pointer receiver.
package named

type Tags []string

func (t Tags) Has(tag string) bool {
	for _, x := range t {
		if x == tag {
			return true
		}
	}
	return false
}

// Add skips a tag that is there already.
func (t *Tags) Add(tag string) {
	if t.Has(tag) {
		return
	}
	*t = append(*t, tag)
}

// AddAll adds every tag, also one that is there already.
func (t *Tags) AddAll(tags []string) {
	for _, tag := range tags {
		*t = append(*t, tag)
	}
}

func (t *Tags) Len() int { return len(*t) }
func (t *Tags) Reset()   { *t = nil }

// Once adds the same tag twice.
func Once(tag string) int {
	var t Tags
	t.Add(tag)
	t.Add(tag)
	return t.Len()
}

type Stack []int

// First changes the element at the bottom.
func (s *Stack) First(x int) { (*s)[0] = x }

func (s *Stack) Push(x int) { *s = append(*s, x) }

func (s *Stack) Pop() (int, bool) {
	last := len(*s) - 1
	if last < 0 {
		return 0, false
	}
	x := (*s)[last]
	*s = (*s)[:last]
	return x, true
}

// Reverse gives two numbers back in the other order.
func Reverse(a, b int) (int, int) {
	var s Stack
	s.Push(a)
	s.Push(b)
	x, _ := s.Pop()
	y, _ := s.Pop()
	return x, y
}

type Count uint8

func (c *Count) Inc() { *c++ }

func (c *Count) Take(n Count) bool {
	if *c < n {
		return false
	}
	*c -= n
	return true
}

type Mode string

func (m *Mode) Set(s string) *Mode { *m = Mode(s); return m }

type Tally struct{ names []string }

func contains(xs []string, s string) bool {
	for _, x := range xs {
		if x == s {
			return true
		}
	}
	return false
}

// Note calls a function with a loop before it writes.
func (t *Tally) Note(name string) bool {
	if contains(t.names, name) {
		return false
	}
	t.names = append(t.names, name)
	return true
}
