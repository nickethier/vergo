// Package tally has functions that fill maps of their own.
package tally

type (
	Set  map[string]struct{}
	User struct {
		Name string
		Age  int
	}
	Seen struct {
		Even bool
		N    int8
	}
)

func Count(xs []string) map[string]int {
	counts := map[string]int{}
	for _, x := range xs {
		counts[x]++
	}
	return counts
}

func Dedup(xs []string) []string {
	seen := map[string]bool{}
	var out []string
	for _, x := range xs {
		if !seen[x] {
			seen[x] = true
			out = append(out, x)
		}
	}
	return out
}

func Unique(xs []int) []int {
	seen := make(map[int]struct{}, len(xs))
	out := make([]int, 0, len(xs))
	for _, x := range xs {
		if _, ok := seen[x]; ok {
			continue
		}
		seen[x] = struct{}{}
		out = append(out, x)
	}
	return out
}

func ByName(users []User) map[string]User {
	index := make(map[string]User, len(users))
	for _, u := range users {
		index[u.Name] = u
	}
	return index
}

func NewSet(names ...string) Set {
	s := Set{}
	for _, name := range names {
		s[name] = struct{}{}
	}
	return s
}

func (s Set) self() Set { return s }

func Self(name string) Set {
	s := Set{"x": {}}
	s[name] = struct{}{}
	return s.self()
}

func Merge(a, b map[string]int) map[string]int {
	out := make(map[string]int, len(a)+len(b))
	for k, v := range a {
		out[k] = v
	}
	for k, v := range b {
		out[k] = v
	}
	return out
}

// Invert loses an entry if two have the same element, and which one depends on
// the order. The samples have different ones.
func Invert(m map[string]int) map[int]string {
	out := map[int]string{}
	for k, v := range m {
		out[v] = k
	}
	return out
}

// Literal has its constant entries first, because the Go compiler adds them first.
// The language does not specify which of two equal keys counts.
func Literal(key string, n int) map[string]int { return map[string]int{"a": 1, "b": 2, key: n} }

func Copied(key string, n int) map[string]int {
	m := map[string]int{key: n}
	m["a"] += 2
	delete(m, "b")
	return m
}

func Forget(xs, gone []string) map[string]int {
	m := map[string]int{}
	for i, x := range xs {
		if x == "" {
			clear(m)
			continue
		}
		m[x] += i
	}
	for _, x := range gone {
		delete(m, x)
	}
	return m
}

// Return deletes a key and adds it again.
func Return(xs []int) (map[int]int, int) {
	m, most := map[int]int{}, 0
	for i, x := range xs {
		delete(m, x)
		m[x-1]++
		m[x] = i
		most = max(most, len(m))
	}
	return m, most
}

func Distinct(xs []string) int {
	seen := map[string]bool{}
	for _, x := range xs {
		seen[x] = true
	}
	return len(seen)
}

func TwoSum(xs []int, sum int) (int, int) {
	at := map[int]int{}
	for i, x := range xs {
		if j, ok := at[sum-x]; ok {
			return j, i
		}
		at[x] = i
	}
	return -1, -1
}

func Until(xs []int, stop int) map[int]int {
	at := map[int]int{}
	for i, x := range xs {
		if x == stop {
			return at
		}
		at[x] = i
	}
	return nil
}

func Kinds(xs []int) []int {
	var out []int
	for _, x := range xs {
		seen := map[int]bool{}
		for _, y := range xs {
			seen[x*y] = true
		}
		out = append(out, len(seen))
	}
	return out
}

func Sums(xs []int) map[int]int {
	sums := map[int]int{}
	for _, x := range xs {
		for _, y := range xs {
			sums[x+y]++
		}
	}
	return sums
}

func level(levels map[string]int, name string) int {
	if n, ok := levels[name]; ok {
		return n
	}
	return 1
}

func Levels(names []string) int {
	levels, total := map[string]int{}, 0
	for _, name := range names {
		n := level(levels, name)
		levels[name] = 2 * n
		total += n
	}
	return total
}

func Or(m map[string]int) map[string]int {
	if len(m) == 0 {
		return Literal("c", 3)
	}
	return m
}

// Chosen returns one of three maps after the last write to any.
func Chosen(xs []int, first bool) map[int]int {
	a, b := map[int]int{}, map[int]int{}
	for i, x := range xs {
		a[x] = i
		b[i] = x
	}
	m := a
	if len(xs) > 3 {
		m = nil
	} else if first {
		m = b
	}
	return m
}

func Both(xs []int) (map[int]int, map[int]int) {
	m := map[int]int{}
	for _, x := range xs {
		m[x]++
	}
	return m, m
}

func Swap(xs []int) (map[int]int, map[int]int) {
	a, b := map[int]int{}, map[int]int{}
	for _, x := range xs {
		a[x], b[a[x]] = b[x]+1, a[x]
	}
	return b, a
}

func Narrow(xs []int) map[uint8]int8 {
	m := map[uint8]int8{}
	for _, x := range xs {
		m[uint8(x*100)] += 100
	}
	return m
}

func Structs(xs []int) map[bool]Seen {
	m := map[bool]Seen{}
	for _, x := range xs {
		s := m[x > 1]
		s.Even = x%2 == 0
		s.N += 100
		m[x > 1] = s
	}
	return m
}

// Next panics on the last element.
func Next(xs []int) map[int]int {
	m := map[int]int{}
	for i, x := range xs {
		m[x] = xs[i+1]
	}
	return m
}

type total struct{ orders, customers int }

func (t *total) add(customers []string) int {
	seen := map[string]bool{}
	for _, c := range customers {
		t.orders++
		if !seen[c] {
			seen[c] = true
			t.customers++
		}
	}
	return len(seen)
}

func Totals(a, b []string) (int, int, int) {
	var t total
	n := t.add(a)
	n += t.add(b)
	return t.orders, t.customers, n
}

func CountOf(xs []string, x string) (int, bool) {
	n, ok := Count(xs)[x]
	return n, ok
}

func Later(xs []int) (bool, int) {
	seen := map[int]bool{}
	has := func(x int) bool { return seen[x] }
	for _, x := range xs {
		seen[x] = true
	}
	return has(2), len(seen)
}
