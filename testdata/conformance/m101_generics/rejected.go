package generics

import "slices"

// Concat makes a list of its arguments, and strings have no such list yet.
func Concat(a, b []string) []string { return slices.Concat(a, b) }

// Turned changes the elements of a list of strings.
func Turned(xs []string) []string {
	c := slices.Clone(xs)
	slices.Reverse(c)
	return c
}

// Bare compares with nil, which is no empty list in Go. Vergo tells them apart since
// milestone 130.
func Bare[T any](xs []T) bool { return xs == nil }

func Absent(xs []string) bool { return Bare(xs) }

func wrap[T any](x T) int {
	type box struct{ v T }
	b := box{x}
	_ = b
	return 1
}

// Declared calls a generic function with a type of its own.
func Declared(s string) int { return wrap(s) }

// Tree refers to itself.
type Tree[T any] struct {
	parts []*Tree[T]
	value T
}

func (t *Tree[T]) Depth() int {
	depth := 0
	for _, part := range t.parts {
		depth = max(depth, part.Depth())
	}
	return 1 + depth
}
