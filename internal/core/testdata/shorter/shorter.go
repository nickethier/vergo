// Package shorter takes the first elements of slices and appends after them.
package shorter

type Stack struct {
	Items []int
	Peak  int
}

func (s *Stack) Push(n int) {
	s.Items = append(s.Items, n)
	s.Peak = max(s.Peak, len(s.Items))
}

func (s *Stack) Pop() (int, bool) {
	if len(s.Items) == 0 {
		return 0, false
	}
	n := s.Items[len(s.Items)-1]
	s.Items = s.Items[:len(s.Items)-1]
	return n, true
}

func (s *Stack) Clear() { s.Items = s.Items[:0] }

// Replaced writes over the last element of its argument.
func Replaced(s Stack, n int) (Stack, int) {
	old, _ := s.Pop()
	s.Push(n)
	return s, old
}

func Emptied(s Stack, n int) Stack {
	s.Clear()
	s.Push(n)
	s.Push(n + 1)
	return s
}

func Calculated(a, b, c int) (int, int) {
	var s Stack
	s.Push(a)
	s.Push(b)
	x, _ := s.Pop()
	s.Push(x + c)
	y, _ := s.Pop()
	z, _ := s.Pop()
	return y - z, s.Peak
}

func Balanced(s string) bool {
	var stack []byte
	for i := 0; i < len(s); i++ {
		switch c := s[i]; c {
		case '(', '[':
			stack = append(stack, c)
		case ')', ']':
			if len(stack) == 0 || (stack[len(stack)-1] == '(') != (c == ')') {
				return false
			}
			stack = stack[:len(stack)-1]
		}
	}
	return len(stack) == 0
}

func Page(xs []string, offset, limit int) []string {
	if offset < 0 || limit < 0 || offset >= len(xs) {
		return nil
	}
	end := len(xs)
	if limit < end-offset {
		end = offset + limit
	}
	return xs[offset:end]
}

func Removed(xs []int, i int) []int { return append(xs[:i], xs[i+1:]...) }

func RemovedCopy(xs []int, i int) ([]int, []int) {
	out := append([]int{}, xs[:i]...)
	return append(out, xs[i+1:]...), xs
}

func Clipped(xs []string, n int) []string { return xs[:min(n, len(xs))] }

func WithoutLast(xs []string) []string {
	for len(xs) > 0 && xs[len(xs)-1] == "" {
		xs = xs[:len(xs)-1]
	}
	return xs
}

func first(xs []int) []int { return xs[:1] }

// Restarted appends to a part that a function returned.
func Restarted(xs []int, n int) []int { return append(first(xs), n) }

// Before reads an element and then writes over it.
func Before(xs []int, n int) (int, []int) {
	old := xs[0]
	return old, append(xs[:0], n)
}

// LastOf appends to its argument at each visit and keeps only the last result.
func LastOf(xs []int, n int) []int {
	var out []int
	for i := range n {
		out = append(xs[:0], i)
	}
	return out
}

// Middle appends to a part in the middle of a slice that it made.
func Middle(n int) []int {
	out := make([]int, 4)
	out[1] = n
	part := out[1:3]
	return append(part, n+1)
}
