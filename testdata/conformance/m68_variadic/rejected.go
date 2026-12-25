package variadic

import "fmt"

type Option func(*Limit)

// Functional options are functions.
func Build(options ...Option) Limit {
	var l Limit
	for _, o := range options {
		o(&l)
	}
	return l
}

func Count(xs ...any) int { return len(xs) }

func Mixed(n int) int { return Count(n, "a") }

func Text(n int) string { return fmt.Sprint(n) }

// The caller could see the change in a slice that it passed with ...
func Clear(names ...string) { names[0] = "" }

func Lists(xs ...[]int) int { return len(xs) }
