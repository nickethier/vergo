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

func ByAge(users []User) map[int][]User {
	groups := map[int][]User{}
	for _, u := range users {
		groups[u.Age] = append(groups[u.Age], u)
	}
	return groups
}

func Initials(xs []string) map[bool][]string {
	groups := make(map[bool][]string)
	for _, x := range xs {
		groups[x == "a"] = append(groups[x == "a"], x)
	}
	return groups
}

func Indexes(xs []string) map[string][]int {
	at := map[string][]int{}
	for i, x := range xs {
		at[x] = append(at[x], i)
	}
	return at
}

// Regroup starts groups again, with and without elements.
func Regroup(xs []int) (map[int][]int, int) {
	groups, most := map[int][]int{}, 0
	for i, x := range xs {
		switch x {
		case 0:
			delete(groups, 3)
		case 1:
			groups[x] = nil
		case 3:
			groups[2] = []int{i}
		}
		groups[x] = append(groups[x], i, x)
		most = max(most, len(groups[x]))
	}
	return groups, most
}

// Last returns a group that nothing extends any more.
func Last(xs []string) (map[string][]int, []int) {
	groups := map[string][]int{}
	var last []int
	for i, x := range xs {
		groups[x] = append(groups[x], i)
		last = groups[x]
	}
	return groups, last
}

// Shared puts one slice under every key and only reads the map.
func Shared(xs []int) map[int][]int {
	m := map[int][]int{}
	for _, x := range xs {
		m[x] = xs
	}
	return m
}

// Sum reads a group of the map of a callee.
func Sum(xs []string, x string) int {
	sum := 0
	for _, i := range Indexes(xs)[x] {
		sum += i
	}
	return sum
}

func Members(groups map[string][]int, name string) (int, bool) {
	sum := 0
	for _, n := range groups[name] {
		sum += n
	}
	_, ok := groups[name]
	return sum, ok
}

func Joined(a, b map[string][]int) map[string][]int {
	out := map[string][]int{}
	for k, xs := range a {
		out[k] = append(out[k], xs...)
	}
	for k, xs := range b {
		out[k] = append(out[k], xs...)
	}
	return out
}

func Together(xs, ys []string) int { return len(Count(xs)) + len(Count(ys)) }

func Allowed(names []string, name string) bool {
	_, ok := NewSet(names...)[name]
	return ok
}

func Most(xs []string) int {
	counts, most := Count(xs), 0
	for _, x := range xs {
		most = max(most, counts[x])
	}
	return most
}

// open returns a map from a method that changes its receiver.
func (t *total) open(came, left []string) map[string]bool {
	open := map[string]bool{}
	for _, c := range came {
		if c == "" {
			clear(open)
		}
		open[c] = true
		t.orders++
	}
	for _, c := range left {
		delete(open, c)
	}
	t.customers += len(open)
	return open
}

func (t *total) known(open map[string]bool, name string) bool {
	if open[name] {
		t.orders++
	}
	return open[name]
}

func Opened(came, left []string, name string) (map[string]bool, bool, int, int) {
	var t total
	open := t.open(came, left)
	known := t.known(open, name)
	return open, known, t.orders, t.customers
}

type row struct {
	seen map[int]int
	n    int
}

// Rows puts a map in a struct in each pass.
func Rows(xs []int) int {
	var last row
	n := 0
	for i, x := range xs {
		seen := map[int]int{}
		for _, y := range xs {
			seen[y] += last.seen[y] + 1
		}
		last = row{seen, i}
		n += last.seen[x] + last.n
	}
	return n
}
