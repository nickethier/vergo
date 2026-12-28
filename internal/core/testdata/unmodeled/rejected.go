package unmodeled

import "slices"

// Each of these depends on what a field without a model holds.

func Compares(a, b Entry) bool          { return a == b }
func Contains(es []Entry, e Entry) bool { return slices.Contains(es, e) }

func (s *Server) Call() int { s.n = 3; s.hook(); return s.n }

// The function runs, so it does change n.
func Runs(n int) int {
	s := NewServer(nil, nil, nil, func() int { n++; return n }, "")
	s.hook()
	return n
}

type Tree struct {
	Kids []Tree
	Meta any
	N    int
}

func Kids(t Tree) int { return len(t.Kids) }

// Go panics for a nil pointer before it stores anything.
func Nil(m any) int {
	var e *Entry
	return e.Mark(m)
}

func Changed(x int) int {
	o := between(1, 2)
	o.apply = func(b *Box) { b.Low = x }
	return NewBox(o).Low
}
