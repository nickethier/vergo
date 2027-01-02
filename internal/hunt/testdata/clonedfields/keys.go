package clonedfields

import "maps"

func Direct(s stock, key string) int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		s.M[k] = v + 1
	}
	return s.M[key]
}

func Scalar(s stock) int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		s.M[k] = v + 1
	}
	return s.N
}

func set[M ~map[string]int](m M, k string, v int) { m[k] = v }

func GenericSet(s named, key string) int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		set(s.M, k, v+1)
	}
	return s.M[key]
}

func Address(s stock, key string) int {
	p := &s.M
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		s.M[k] = v + 1
	}
	return (*p)[key]
}

func AliasOfClone(s stock, key string) int {
	s.M = maps.Clone(s.M)
	old := s.M
	for k, v := range s.M {
		s.M[k] = v + 1
	}
	return old[key]
}

func ShadowMap(s stock, key string) int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		s := one(v)
		s.M[k] = v + 1
	}
	return s.M[key]
}

// With two keys the second iteration must see the first store, whichever
// key comes first. A snapshot of both old values gives a different sum.
func ShadowKey(x int) int {
	s := stock{M: map[string]int{"a": x, "b": x}}
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		k := other(k)
		s.M[k] = v + 1
	}
	return s.M["a"] + s.M["b"]
}

func other(k string) string {
	if k == "a" {
		return "b"
	}
	return "a"
}

func indirectSet[M ~map[string]int](m M, k string, v int) { m[other(k)] = v }

func OtherKey(x int) int {
	s := stock{M: map[string]int{"a": x, "b": x}}
	s.M = maps.Clone(s.M)
	for k, v := range s.M {
		indirectSet(s.M, k, v+1)
	}
	return s.M["a"] + s.M["b"]
}
