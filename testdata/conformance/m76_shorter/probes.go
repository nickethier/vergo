// Package shorter has functions that keep the first elements of a slice.
package shorter

// Stack keeps numbers. The last one is on top.
type Stack struct{ Items []int }

// Push puts n on top.
func (s *Stack) Push(n int) { s.Items = append(s.Items, n) }

// Pop removes the number on top. It reports false when there is none.
func (s *Stack) Pop() (int, bool) {
	if len(s.Items) == 0 {
		return 0, false
	}
	n := s.Items[len(s.Items)-1]
	s.Items = s.Items[:len(s.Items)-1]
	return n, true
}

// Replace changes the number on top and returns the old one.
func Replace(s Stack, n int) (Stack, int) {
	old, _ := s.Pop()
	s.Push(n)
	return s, old
}

// Page returns at most limit items from offset on.
func Page(items []string, offset, limit int) []string {
	if offset < 0 || limit < 0 || offset >= len(items) {
		return nil
	}
	end := len(items)
	if limit < end-offset {
		end = offset + limit
	}
	return items[offset:end]
}

// Remove takes out the element at i. It writes the memory of xs.
func Remove(xs []int, i int) []int { return append(xs[:i], xs[i+1:]...) }

// Balanced reports whether each bracket is closed.
func Balanced(s string) bool {
	var open []byte
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			open = append(open, ')')
		case '[':
			open = append(open, ']')
		case ')', ']':
			if len(open) == 0 || open[len(open)-1] != s[i] {
				return false
			}
			open = open[:len(open)-1]
		}
	}
	return len(open) == 0
}

// Filter writes the slice that it reads. It never writes an element that it has
// not read.
func Filter(xs []int) []int {
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	return out
}
