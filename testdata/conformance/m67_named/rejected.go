package named

type Codes map[string]int

func (c *Codes) Put(k string, v int) { (*c)[k] = v }

type Grid [4]int

func (g *Grid) Put(i, v int) { g[i] = v }

// First writes an element that other slices may share.
func (s *Stack) First(x int) { (*s)[0] = x }

// Fork keeps a slice that a later append writes to.
func (s *Stack) Fork(a, b int) Stack {
	old := *s
	*s = append(*s, a)
	return append(old, b)
}

// Order reads the stack in the same expression as a call that changes it.
func Order(s Stack) (int, int) { return len(s), s.drop() }

func (s *Stack) drop() int {
	x := (*s)[0]
	*s = (*s)[1:]
	return x
}

// Leak lets the address leave the function.
func Leak(a int) *Stack {
	s := Stack{}
	s.Push(a)
	return &s
}

func Shared(s *Stack) int { return len(*s) }

// Delayed keeps the slice of an earlier pass, and appends to it later.
func Delayed(n int) int {
	var s, t Stack
	for i := range n {
		t = s
		s.Push(i)
	}
	t.Push(9)
	return s[len(s)-1]
}
