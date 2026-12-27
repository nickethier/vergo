// Package linked has functions on lists and trees, and functions that call
// themselves.
package linked

type Node struct {
	Val  int
	Next *Node
}

func (n *Node) Len() int {
	count := 0
	for ; n != nil; n = n.Next {
		count++
	}
	return count
}

func (n *Node) Sum() int {
	if n == nil {
		return 0
	}
	return n.Val + n.Next.Sum()
}

func Find(n *Node, val int) *Node {
	for n != nil && n.Val != val {
		n = n.Next
	}
	return n
}

func Push(n *Node, val int) *Node { return &Node{val, n} }

func Append(a, b *Node) *Node {
	if a == nil {
		return b
	}
	return &Node{a.Val, Append(a.Next, b)}
}

func Reverse(n *Node) *Node {
	var out *Node
	for ; n != nil; n = n.Next {
		out = &Node{Val: n.Val, Next: out}
	}
	return out
}

func Of(vals []int) *Node {
	var out *Node
	for _, val := range vals {
		out = &Node{val, out}
	}
	return out
}

// Two has the list in a local variable first.
func Two(a, b int) *Node {
	n := Node{Val: a}
	n.Next = &Node{Val: b}
	return &n
}

// Second panics for a list with fewer than two nodes.
func Second(n *Node) int { return n.Next.Val }

// Last panics for nil.
func Last(n *Node) int {
	if n.Next == nil {
		return n.Val
	}
	return Last(n.Next)
}

func Split(n *Node) (int, *Node, bool) {
	if n == nil {
		return 0, nil, false
	}
	return n.Val, n.Next, true
}

func Tail(n Node) *Node { return n.Next }

// Lens reads lists in a slice.
func Lens(lists []*Node) int {
	total := 0
	for _, n := range lists {
		total = 10*total + n.Len()
	}
	return total
}

type Queue struct {
	Head *Node
	Name string
}

func (q Queue) With(val int) Queue { return Queue{Push(q.Head, val), q.Name + "+"} }

func (q *Queue) Len() int {
	if q == nil {
		return -1
	}
	return q.Head.Len()
}

type Point struct {
	X int8
	Y uint16
}

type Tree struct {
	Name        string
	At          Point
	Open        bool
	Left, Right *Tree
}

func (t *Tree) Size() int {
	if t == nil {
		return 0
	}
	return 1 + t.Left.Size() + t.Right.Size()
}

func (t *Tree) Depth() int {
	if t == nil {
		return 0
	}
	return 1 + max(t.Left.Depth(), t.Right.Depth())
}

func (t *Tree) Mirror() *Tree {
	if t == nil {
		return nil
	}
	return &Tree{t.Name, t.At, !t.Open, t.Right.Mirror(), t.Left.Mirror()}
}

func (t *Tree) Path(name string) string {
	switch {
	case t == nil:
		return "?"
	case t.Name == name:
		return "."
	case name < t.Name:
		return "l" + t.Left.Path(name)
	}
	return "r" + t.Right.Path(name)
}

func (t *Tree) Spot(open bool) Point {
	for ; t != nil; t = t.Left {
		if t.Open == open {
			return t.At
		}
	}
	return Point{X: -1}
}

// Ring has the pointer twice, and one field without a model.
type Ring struct {
	Notes    []string
	Out, Ins *Ring
	N        uint8
}

func (r *Ring) Total() uint8 {
	if r == nil {
		return 0
	}
	return r.N + r.Out.Total() + 2*r.Ins.Total()
}

type Item[T any] struct {
	Val  T
	Next *Item[T]
}

func (i *Item[T]) Count() int {
	if i == nil {
		return 0
	}
	return 1 + i.Next.Count()
}

func Words(i *Item[string]) int { return i.Count() }

// Functions on numbers, strings and slices that call themselves.

func Fact(n int) int {
	if n <= 1 {
		return 1
	}
	return n * Fact(n-1)
}

func Fib(n int) int {
	if n < 2 {
		return n
	}
	return Fib(n-1) + Fib(n-2)
}

func GCD(a, b int) int {
	if b == 0 {
		return a
	}
	return GCD(b, a%b)
}

func DivMod(a, b uint8) (uint8, uint8) {
	if b == 0 || a < b {
		return 0, a
	}
	q, r := DivMod(a-b, b)
	return q + 1, r
}

func Total(xs []int) int {
	if len(xs) == 0 {
		return 0
	}
	return xs[0] + Total(xs[1:])
}

// Down panics below zero.
func Down(n int) int {
	if n < 0 {
		panic("negative")
	}
	if n == 0 {
		return 7
	}
	return Down(n - 1)
}

func Digits(n uint8) string {
	if n < 10 {
		return string('0' + n)
	}
	return Digits(n/10) + string('0'+n%10)
}

// Facts calls a function that calls itself in each pass of a loop.
func Facts(n int) int {
	total := 0
	for i := range n {
		total += Fact(i)
	}
	return total
}

// Nested gives a result to the next call.
func Nested(n int) int {
	if n > 5 {
		return n - 1
	}
	return Nested(Nested(n + 2))
}
