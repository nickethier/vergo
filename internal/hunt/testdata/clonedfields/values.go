package clonedfields

import "maps"

func NilWrite(s stock) int {
	s.M = maps.Clone(s.M)
	s.M["k"]++
	return s.M["k"]
}

func NilRange(s stock) bool {
	s.M = maps.Clone(s.M)
	for k := range s.M {
		s.M[k]++
	}
	return s.M == nil
}

func OldNil(x int) bool {
	s := stock{}
	s.M = maps.Clone(s.M)
	m := s.M
	s.M = map[string]int{"k": x}
	for k := range s.M {
		s.M[k]++
	}
	return m == nil
}

func OldNonNil(x int) bool {
	s := one(x)
	s.M = maps.Clone(s.M)
	m := s.M
	for k := range s.M {
		s.M[k]++
	}
	s.M = nil
	return m == nil
}

func Shallow(x int) int {
	type cache struct{ M map[string]map[string]int }
	s := cache{M: map[string]map[string]int{"k": {"a": x}}}
	t := s
	t.M = maps.Clone(t.M)
	for k, v := range t.M {
		v["a"]++
		t.M[k] = map[string]int{"a": x}
	}
	return s.M["k"]["a"] - t.M["k"]["a"]
}

func SharedSlice(x int) int {
	type cache struct{ M map[string][]int }
	s := cache{M: map[string][]int{"k": {x}}}
	t := s
	t.M = maps.Clone(t.M)
	for k, v := range t.M {
		v[0]++
		t.M[k] = []int{x}
	}
	return s.M["k"][0] - t.M["k"][0]
}

func StillNil(s stock) bool {
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		s.M[k] = v + 1
	}
	return s.M == nil
}

func WriteAfter(s stock) int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		s.M[k] = v + 1
	}
	s.M["k"] = 2
	return s.M["k"]
}

func Divide(s stock, n int) int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		s.M[k] = v / n
	}
	return s.N
}

func Explicit(s named, key string) int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		set[table](s.M, k, v+2)
	}
	return s.M[key]
}
