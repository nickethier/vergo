package lists

// The model has no list without an end.

func Cycle() int {
	n := &Node{Val: 3}
	n.Next = n
	return n.Next.Next.Val
}

func Ring() int {
	a := &Node{Val: 3}
	b := &Node{Next: a}
	a.Next = b
	return a.Next.Next.Val
}

// A copy of the struct would miss a write that comes after the pointer.

func Late() int {
	n := &Node{Val: 3}
	first := &Node{Next: n}
	n.Val = 5
	return first.Next.Val
}

func ByCall() int {
	n := &Node{Val: 3}
	first := &Node{Next: n}
	set(n, 5)
	return first.Next.Val
}

func set(n *Node, val int) { n.Val = val }

func AppendHere(n *Node, val int) {
	for n.Next != nil {
		n = n.Next
	}
	n.Next = &Node{Val: val}
}

func Build(count int) *Node {
	first := &Node{}
	last := first
	for i := range count {
		last.Next = &Node{Val: i}
		last = last.Next
	}
	return first
}

// Two equal nodes can have different addresses.
func Same(a, b *Node) bool { return a == b }

// Dir has its parts in a slice.
type Dir struct {
	Name string
	Dirs []*Dir
}

func (d *Dir) Count() int {
	count := 1
	for _, sub := range d.Dirs {
		count += sub.Count()
	}
	return count
}

// Vergo has no model for functions with a loop that call themselves.
func Choices(n int) int {
	count := 1
	for i := range n {
		count += Choices(i)
	}
	return count
}

// Drain writes to the slice.
func Drain(xs []int) {
	if len(xs) != 0 {
		xs[0] = 0
		Drain(xs[1:])
	}
}

// Left and Right call each other, and Left does more after the call.
func Left(t *Tree) int {
	if t == nil {
		return 0
	}
	return 1 + Right(t.Left)
}

func Right(t *Tree) int {
	if t == nil {
		return 0
	}
	return 1 + Left(t.Right)
}
