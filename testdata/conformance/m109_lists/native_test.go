package lists

import "testing"

// The results that a model with copies would get wrong.
func TestSharedNodes(t *testing.T) {
	if Cycle() != 3 || Ring() != 3 || Late() != 5 || ByCall() != 5 {
		t.Error("a pointer does not lead to the last value")
	}
	n := &Node{Val: 1}
	if AppendHere(n, 2); n.Len() != 2 || Build(3).Len() != 4 || Same(n, &Node{Val: 1, Next: n.Next}) || !Same(n, n) {
		t.Error("wrong list")
	}
}

func TestOthers(t *testing.T) {
	dir := &Dir{Dirs: []*Dir{{}, {Dirs: []*Dir{{}}}}}
	tree := (*Tree)(nil).Insert(2).Insert(1).Insert(3)
	xs := []int{1, 2}
	if Drain(xs); dir.Count() != 4 || Choices(3) != 8 || Left(tree) != 2 || Right(tree) != 2 || xs[0]+xs[1] != 0 {
		t.Error("wrong results")
	}
}
