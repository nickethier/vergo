package shorter

// Filter writes the slice that it reads. It would be right, because it never
// writes an element that it has not read, but Vergo does not know that.
func Filter(xs []int) []int {
	out := xs[:0]
	for _, x := range xs {
		if x > 0 {
			out = append(out, x)
		}
	}
	return out
}

// Original returns a slice after writing over its elements.
func Original(xs []int) ([]int, []int) {
	out := append(xs[:0], 1)
	return out, xs
}

// Snapshot keeps a copy of a stack, which shares its memory.
func Snapshot(n int) (int, bool) {
	var s Stack
	s.Push(1)
	old := s
	s.Pop()
	s.Push(n)
	return old.Pop()
}

func head(xs []int) []int { return xs[:1] }

// Head writes over the second element through the result of a call.
func Head(xs []int, n int) int {
	out := append(head(xs), n)
	return out[0] + xs[1]
}

// Rest reads another part of the slice.
func Rest(n int) (int, int) {
	xs := []int{1, 2, 3}
	rest := xs[1:]
	out := append(xs[:1], n)
	return out[1], rest[0]
}

// Tail reads a part that was taken by a call.
func Tail(xs []int, n int) int {
	first := head(xs)
	xs = append(xs[:0], n)
	return xs[0] + first[0]
}

// Lagging returns the result of the visit before the last one. The last visit
// wrote over it.
func Lagging(xs []int, n int) []int {
	var last, now []int
	for i := range n {
		last, now = now, append(xs, i)
	}
	if len(now) == 0 {
		return nil
	}
	return last
}

// Behind appends to a slice while another variable may hold its memory.
func Behind(xs []int, n int) []int {
	var now, last []int
	next := xs
	for i := range n {
		last = append(now, i)
		now, next = next, xs
	}
	return last
}

func extended(xs, ys []int, v int) int { return append(ys, v)[0] + xs[len(xs)-1] }

// Overlap passes a slice and its first element. The append changes xs[1],
// which extended reads later.
func Overlap(xs []int, v int) int { return extended(xs, xs[:1], v) }

// Through does the same one call further away.
func Through(xs []int, v int) int { return forward(xs, xs[:1], v) }

func forward(xs, ys []int, v int) int { return extended(xs, ys, v) }

type pair struct{ A, B []int }

func (p pair) extended(v int) int { return append(p.A, v)[0] + p.B[1] }

// Fields passes both in one struct.
func Fields(xs []int, v int) int { return pair{xs[:1], xs}.extended(v) }

func restart(xs []string, x string) []string { return append(xs[:0], x) }

// Literal reads a literal after a call wrote over it. An append in Literal
// itself would copy the literal, which has no spare capacity.
func Literal(a, b string) string {
	xs := []string{a, b}
	ys := restart(xs, "z")
	return xs[0] + ys[0]
}

func (s *Stack) restart(n int) { s.Items = append(s.Items[:0], n) }

// Kept does the same with a literal that a struct holds.
func Kept(n int) int {
	xs := []int{1, 2}
	s := Stack{xs}
	s.restart(n)
	return xs[0]
}
