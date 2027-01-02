package clonedfields

import "maps"

func bump(m map[string]int, k string) { m[k]++ }

func Helper(x int) int {
	s := one(x)
	s.M = maps.Clone(s.M)
	for k := range s.M {
		bump(s.M, k)
	}
	return s.M["k"]
}

func (s *stock) inc(k string) { s.M[k]++ }

func Method(x int) int {
	s := one(x)
	s.M = maps.Clone(s.M)
	for k := range s.M {
		s.inc(k)
	}
	return s.M["k"]
}

func CaptureField(x int) int {
	s := one(x)
	m := s.M
	f := func(k string) { s.M[k]++ }
	s.M = maps.Clone(s.M)
	for k := range s.M {
		f(k)
	}
	return s.M["k"] - m["k"]
}

func CaptureOld(x int) int {
	s := one(x)
	m := s.M
	f := func(k string) { m[k]++ }
	s.M = maps.Clone(s.M)
	for k := range s.M {
		f(k)
	}
	return s.M["k"] - m["k"]
}

func CaptureClone(x int) int {
	s := one(x)
	s.M = maps.Clone(s.M)
	m := s.M
	f := func() int { return m["k"] }
	for k := range s.M {
		s.M[k]++
	}
	return f()
}

func ReplaceDuringRange(x int) int {
	s := one(x)
	s.M = maps.Clone(s.M)
	m := s.M
	for k, v := range s.M {
		s.M = map[string]int{"k": x}
		s.M[k] = v + 1
	}
	return m["k"] - s.M["k"]
}

func RecloneDuringRange(x int) int {
	s := one(x)
	s.M = maps.Clone(s.M)
	m := s.M
	for k := range s.M {
		s.M = maps.Clone(s.M)
		s.M[k]++
	}
	return s.M["k"] - m["k"]
}

func ClearDuringRange(x int) int {
	s := stock{M: map[string]int{"a": x, "b": x + 1}}
	s.M = maps.Clone(s.M)
	count := 0
	for range s.M {
		count++
		clear(s.M)
	}
	return count
}

func CrossRead(x int) int {
	// The first key is arbitrary. The second write reads the first
	// write's result. Exactly one entry must be x+2.
	s := stock{M: map[string]int{"a": x, "b": x}}
	s.M = maps.Clone(s.M)
	for k := range s.M {
		if k == "a" {
			s.M[k] = s.M["b"] + 1
		} else {
			s.M[k] = s.M["a"] + 1
		}
	}
	return s.M["a"] + s.M["b"]
}
