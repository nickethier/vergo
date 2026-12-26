package tally

import "maps"

// The model of a map is a list without an identity. In Go a write shows under
// every name of the map, so a map that can have a second name must not change
// any more. Each of these functions would have a wrong model otherwise.

func Same(m map[string]int) map[string]int { return m }

func Pick(a, b map[string]int, first bool) map[string]int {
	if first {
		return a
	}
	return b
}

type Config struct{ Levels map[string]int }

func Wrap(levels map[string]int) Config { return Config{Levels: levels} }

func (c Config) Level(name string) int { return c.Levels[name] }

func generic[T any](x T) T { return x }

func sized(m map[string]int) (int, map[string]int) { return len(m), m }

// A callee returned the map, alone or in some other value.

func AfterCall(key string) int {
	m := map[string]int{}
	other := Same(m)
	m[key] = 1
	return other[key]
}

func AfterPick(key string, first bool) int {
	a, b := map[string]int{}, map[string]int{}
	other := Pick(a, b, first)
	b[key] = 1
	return other[key]
}

func AfterGeneric(key string) int {
	m := map[string]int{}
	other := generic(m)
	m[key] = 1
	return other[key]
}

func AfterPair(key string) int {
	m := map[string]int{}
	n, other := sized(m)
	m[key] = 1
	return other[key] + n
}

func AfterWrap(key string) int {
	m := map[string]int{}
	c := Wrap(m)
	m[key] = 1
	return c.Levels[key]
}

func AfterSelf(key string) bool {
	s := Set{}
	other := s.self()
	s[key] = struct{}{}
	return other.Has(key)
}

func (s Set) self() Set { return s }

func AfterValue(key string) int {
	same := Same
	m := map[string]int{}
	other := same(m)
	m[key] = 1
	return other[key]
}

// AfterCallInLoop writes in the pass after the call.
func AfterCallInLoop(keys []string) int {
	m, n := map[string]int{}, 0
	for _, key := range keys {
		other := Same(m)
		m[key]++
		n += len(other)
	}
	return n
}

// Something holds the map.

func InStruct(key string) int {
	m := map[string]int{}
	c := Config{Levels: m}
	m[key] = 1
	return c.Levels[key]
}

func InStructLoop(keys []string) int {
	m, n := map[string]int{}, 0
	for _, key := range keys {
		m[key]++
		c := Config{Levels: m}
		n += c.Level(key)
	}
	return n
}

func ThroughStruct(key string) int {
	m := map[string]int{}
	c := Config{Levels: m}
	c.Levels[key] = 1
	return m[key]
}

func InCopy(key string) int {
	c := Config{Levels: map[string]int{}}
	d := c
	d.Levels[key] = 1
	return c.Levels[key]
}

func InList(key string) int {
	m := map[string]int{}
	all := []map[string]int{m}
	m[key] = 1
	return all[0][key]
}

func InInterface(key string) int {
	m := map[string]int{}
	var x any = m
	m[key] = 1
	return x.(map[string]int)[key]
}

func InMethodValue(key string) int {
	m := map[string]int{}
	level := Wrap(m).Level
	m[key] = 1
	return level(key)
}

func Converted(key string) bool {
	m := map[string]struct{}{}
	s := Set(m)
	m[key] = struct{}{}
	return s.Has(key)
}

// A variable is one of several maps.

func Chosen(key string, first bool) int {
	a, b := map[string]int{}, map[string]int{}
	m := a
	if first {
		m = b
	}
	a[key] = 1
	return m[key]
}

func WrittenChoice(key string, first bool) int {
	a, b := map[string]int{}, map[string]int{}
	m := a
	if first {
		m = b
	}
	m[key] = 1
	return a[key]
}

// Previous reads the map of the pass before, which is still the same map.
func Previous(keys []string) int {
	m, n := map[string]int{}, 0
	var last map[string]int
	for _, key := range keys {
		n += last[key]
		m[key] = 1
		last = m
	}
	return n
}

// Restarted keeps the first map while the loop fills another one.
func Restarted(keys []string) int {
	m := map[string]int{}
	first := m
	for _, key := range keys {
		if key == "" {
			m = map[string]int{}
		}
		m[key] = 1
	}
	return len(first)
}

func Swapped(keys []string) map[string]int {
	a, b := map[string]int{}, map[string]int{}
	for _, key := range keys {
		a[key]++
		a, b = b, a
	}
	return a
}

// Lazy makes its map only when it needs one.
func Lazy(keys []string) map[string]int {
	var m map[string]int
	for _, key := range keys {
		if m == nil {
			m = map[string]int{}
		}
		m[key]++
	}
	return m
}

// A closure writes to the map, or replaces the variable.

func Captured(keys []string) int {
	m := map[string]int{}
	add := func(key string) { m[key]++ }
	for _, key := range keys {
		add(key)
	}
	return len(m)
}

func Deferred(key string) (m map[string]int) {
	m = map[string]int{}
	defer func() { m[key] = 1 }()
	return m
}

func Cleared(key string) map[string]int {
	m := map[string]int{key: 1}
	defer clear(m)
	return m
}

func Address(key string) int {
	m := map[string]int{}
	p := &m
	(*p)[key] = 1
	return m[key]
}

// The map of the caller, or one that a call returned, has another name there.

func Write(m map[string]int, key string) map[string]int {
	m[key] = 1
	return m
}

func Remove(m map[string]int, key string) map[string]int {
	delete(m, key)
	return m
}

func Empty(m map[string]int) map[string]int {
	clear(m)
	return m
}

func WriteCopy(env map[string]string, key string) string {
	other := OrDefaults(env)
	other[key] = "1"
	return env[key]
}

func WriteResult(xs []string, x string) int {
	m := Count(xs)
	m[x] = 1
	return m[x]
}

func (c *Config) Raise(name string) { c.Levels[name]++ }

func Raised(name string) int {
	m := map[string]int{}
	c := Config{Levels: m}
	c.Raise(name)
	return m[name]
}

// The list is in the order of the writes, and Go does not promise that order.

func first(m map[string]int) string {
	for key := range m {
		return key
	}
	return ""
}

func FirstOwn(xs []string) string {
	m := map[string]int{}
	for _, x := range xs {
		m[x]++
	}
	for key := range m {
		return key
	}
	return ""
}

func FirstInCall(xs []string) string { return first(Count(xs)) }

func FirstResult(xs []string) string {
	for key := range Count(xs) {
		return key
	}
	return ""
}

// SameFirst goes over one map twice.
func SameFirst(m map[string]int) bool { return first(m) == first(Same(m)) }

func MergeSelf(m map[string]int) map[string]int { return Merge(m, m) }

// The model cannot tell a nil map from an empty one.

func NilResult(xs []int) bool { return Until(xs, 0) == nil }

func NilSame(m map[string]int) bool { return Same(m) == nil }

// These are sound but have no model yet.

func Clone(m map[string]int) map[string]int { return maps.Clone(m) }

func ByTeam(users []User) map[string]map[string]int {
	teams := map[string]map[string]int{}
	for _, u := range users {
		if teams[u.Team] == nil {
			teams[u.Team] = map[string]int{}
		}
		teams[u.Team][u.Name] = u.Age
	}
	return teams
}

func ByAge(ages []float64) map[float64]int {
	counts := map[float64]int{}
	for _, age := range ages {
		counts[age]++
	}
	return counts
}

func Together(xs, ys []string) int { return len(Count(xs)) + len(Count(ys)) }

func Allowed(names []string, name string) bool { return NewSet(names...).Has(name) }

func Most(xs []string) int {
	counts, most := Count(xs), 0
	for _, x := range xs {
		most = max(most, counts[x])
	}
	return most
}
