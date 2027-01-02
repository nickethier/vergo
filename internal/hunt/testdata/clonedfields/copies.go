// Package clonedfields checks which writes to a map in a copied struct
// reach its caller. All observations are independent of iteration order.
package clonedfields

import "maps"

type stock struct {
	N int
	M map[string]int
}

func one(x int) stock { return stock{N: x, M: map[string]int{"k": x}} }

func (s stock) rewrite() int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		s.M[k] = v + 1
	}
	return s.M["k"]
}

func Receiver(s stock) int { return s.rewrite() }

func Caller(x int) int {
	s := one(x)
	n := s.rewrite()
	return n - s.M["k"]
}

func Copied(x int) int {
	s := one(x)
	t := s
	t.M = maps.Clone(t.M)
	for k, v := range t.M {
		t.M[k] = v + 1
	}
	return t.M["k"] - s.M["k"]
}

func Shared(x int) int {
	s := one(x)
	t := s
	for k, v := range t.M {
		t.M[k] = v + 1
	}
	return t.M["k"] - s.M["k"]
}

func CopyAfter(x int) int {
	s := one(x)
	s.M = maps.Clone(s.M)
	t := s
	for k, v := range s.M {
		s.M[k] = v + 1
	}
	return t.M["k"] - s.M["k"]
}

func TwoClones(x int) int {
	s := one(x)
	s.M = maps.Clone(s.M)
	t := s
	t.M = maps.Clone(t.M)
	for k, v := range s.M {
		s.M[k] = v + 1
	}
	return t.M["k"] - s.M["k"]
}

func Conditional(x int, clone bool) int {
	s := one(x)
	t := s
	if clone {
		t.M = maps.Clone(t.M)
	}
	for k := range t.M {
		t.M[k]++
	}
	return t.M["k"] - s.M["k"]
}

func Restore(x int, restore bool) int {
	s := one(x)
	t := s
	t.M = maps.Clone(t.M)
	if restore {
		t.M = s.M
	}
	for k := range t.M {
		t.M[k]++
	}
	return s.M["k"]
}

func TwoFields(x int) int {
	s := struct{ A, B map[string]int }{}
	s.A = map[string]int{"k": x}
	s.B = maps.Clone(s.A)
	for k := range s.B {
		s.B[k]++
	}
	return s.A["k"] - s.B["k"]
}

type table map[string]int

type named struct{ M table }

func (s named) rewrite() int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		s.M[k] = v + 1
	}
	return s.M["k"]
}

func Named(s named) int { return s.rewrite() }

func copyMap[M ~map[string]int](m M) M { return maps.Clone(m) }

func Generic(s named) int {
	s.M = copyMap(s.M)
	for k := range s.M {
		s.M[k]++
	}
	return s.M["k"]
}
