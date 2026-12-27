// Package lists has lists, trees and functions that call themselves.
package lists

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

func (n *Node) Has(val int) bool {
	for ; n != nil; n = n.Next {
		if n.Val == val {
			return true
		}
	}
	return false
}

func Push(n *Node, val int) *Node { return &Node{Val: val, Next: n} }

func Append(a, b *Node) *Node {
	if a == nil {
		return b
	}
	return &Node{Val: a.Val, Next: Append(a.Next, b)}
}

func Reverse(n *Node) *Node {
	var out *Node
	for ; n != nil; n = n.Next {
		out = Push(out, n.Val)
	}
	return out
}

type Tree struct {
	Key         int
	Left, Right *Tree
}

func (t *Tree) Size() int {
	if t == nil {
		return 0
	}
	return 1 + t.Left.Size() + t.Right.Size()
}

func (t *Tree) Contains(key int) bool {
	switch {
	case t == nil:
		return false
	case key < t.Key:
		return t.Left.Contains(key)
	case key > t.Key:
		return t.Right.Contains(key)
	}
	return true
}

// Insert returns a tree that shares the parts without a change with t.
func (t *Tree) Insert(key int) *Tree {
	switch {
	case t == nil:
		return &Tree{Key: key}
	case key < t.Key:
		return &Tree{t.Key, t.Left.Insert(key), t.Right}
	case key > t.Key:
		return &Tree{t.Key, t.Left, t.Right.Insert(key)}
	}
	return t
}

func Fact(n int) int {
	if n <= 1 {
		return 1
	}
	return n * Fact(n-1)
}

func GCD(a, b int) int {
	if b == 0 {
		return a
	}
	return GCD(b, a%b)
}

func Sum(xs []int) int {
	if len(xs) == 0 {
		return 0
	}
	return xs[0] + Sum(xs[1:])
}
