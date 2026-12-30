// Package tally has functions that fill maps of their own.
package tally

import "errors"

// Count maps each string to the number of times that it occurs.
func Count(xs []string) map[string]int {
	counts := map[string]int{}
	for _, x := range xs {
		counts[x]++
	}
	return counts
}

// Dedup keeps the first of each group of equal strings.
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

// DedupInts does the same with a map without elements.
func DedupInts(xs []int) []int {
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

type User struct {
	Name string
	Team string
	Age  int
}

// ByName is an index. The last user with a name counts.
func ByName(users []User) map[string]User {
	index := make(map[string]User, len(users))
	for _, u := range users {
		index[u.Name] = u
	}
	return index
}

type Set map[string]struct{}

func NewSet(names ...string) Set {
	s := Set{}
	for _, name := range names {
		s[name] = struct{}{}
	}
	return s
}

func (s Set) Has(name string) bool {
	_, ok := s[name]
	return ok
}

// Merge prefers the entries of b.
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

func MergeSelf(m map[string]int) map[string]int { return Merge(m, m) }

func Defaults(host string) map[string]string {
	return map[string]string{"port": "80", "host": host}
}

// Open lists who came and did not leave. "" sends everybody away.
func Open(came, left []string) map[string]bool {
	open := map[string]bool{}
	for _, name := range came {
		if name == "" {
			clear(open)
			continue
		}
		open[name] = true
	}
	for _, name := range left {
		delete(open, name)
	}
	return open
}

func Distinct(xs []string) int {
	seen := map[string]bool{}
	for _, x := range xs {
		seen[x] = true
	}
	return len(seen)
}

// TwoSum stops at the first pair with the sum.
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

// Until returns its map from inside the loop.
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

// Kinds makes a new map for each x.
func Kinds(xs, ys []int) []int {
	var out []int
	for _, x := range xs {
		seen := map[int]bool{}
		for _, y := range ys {
			seen[x*y] = true
		}
		out = append(out, len(seen))
	}
	return out
}

// Sums counts the sums of all pairs.
func Sums(xs, ys []int) map[int]int {
	sums := map[int]int{}
	for _, x := range xs {
		for _, y := range ys {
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

// Levels asks a function about the map that it still fills.
func Levels(names []string) int {
	levels := map[string]int{}
	total := 0
	for _, name := range names {
		n := level(levels, name)
		levels[name] = 2 * n
		total += n
	}
	return total
}

// OrDefaults returns its argument, or a new map.
func OrDefaults(env map[string]string) map[string]string {
	if len(env) == 0 {
		return Defaults("localhost")
	}
	return env
}

// Ages returns a map among other results.
func Ages(users []User) (map[string]int, int, error) {
	ages, oldest := map[string]int{}, 0
	for _, u := range users {
		if u.Age < 0 {
			return nil, 0, errors.New("negative age")
		}
		ages[u.Name] = u.Age
		oldest = max(oldest, u.Age)
	}
	return ages, oldest, nil
}

// Both returns one map under two names.
func Both(xs []string) (map[string]bool, map[string]bool) {
	seen := map[string]bool{}
	for _, x := range xs {
		seen[x] = true
	}
	return seen, seen
}

type Total struct{ Orders, Customers int }

// Add keeps a map only while it runs.
func (t *Total) Add(customers []string) int {
	seen := map[string]bool{}
	for _, c := range customers {
		t.Orders++
		if !seen[c] {
			seen[c] = true
			t.Customers++
		}
	}
	return len(seen)
}

func Totals(a, b []string) (Total, int) {
	var t Total
	n := t.Add(a)
	n += t.Add(b)
	return t, n
}

// CountOf looks up a key in a map that a call returned.
func CountOf(xs []string, x string) (int, bool) {
	n, ok := Count(xs)[x]
	return n, ok
}

// Seen calls a function value that reads the map after the last write.
func Seen(xs []string, x string) bool {
	seen := map[string]bool{}
	has := func(x string) bool { return seen[x] }
	for _, x := range xs {
		seen[x] = true
	}
	return has(x)
}

// Swap has two maps and exchanges their entries.
func Swap(xs []int) (map[int]int, map[int]int) {
	a, b := map[int]int{}, map[int]int{}
	for _, x := range xs {
		a[x], b[a[x]] = b[x]+1, a[x]
	}
	return b, a
}

// Narrow has keys and elements that wrap.
func Narrow(xs []int) map[uint8]int8 {
	m := map[uint8]int8{}
	for _, x := range xs {
		m[uint8(x)] += 100
	}
	return m
}

// Group has the users of each team in their order.
func Group(users []User) map[string][]User {
	groups := map[string][]User{}
	for _, u := range users {
		groups[u.Team] = append(groups[u.Team], u)
	}
	return groups
}

func Positions(xs []string) map[string][]int {
	at := map[string][]int{}
	for i, x := range xs {
		at[x] = append(at[x], i)
	}
	return at
}

// Oldest reads one group of the map of a callee.
func Oldest(users []User, team string) int {
	oldest := 0
	for _, u := range Group(users)[team] {
		oldest = max(oldest, u.Age)
	}
	return oldest
}

// SumOf reads a map of slices that it got.
func SumOf(groups map[string][]int, key string) int {
	sum := 0
	for _, n := range groups[key] {
		sum += n
	}
	return sum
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

// Present returns a map and changes its receiver.
func (t *Total) Present(came, left []string) map[string]bool {
	present := map[string]bool{}
	for _, c := range came {
		t.Orders++
		present[c] = true
	}
	for _, c := range left {
		delete(present, c)
	}
	t.Customers += len(present)
	return present
}

func Captured(keys []string) int {
	m := map[string]int{}
	add := func(key string) { m[key]++ }
	for _, key := range keys {
		add(key)
	}
	return len(m)
}
