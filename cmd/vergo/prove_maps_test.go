package main

import "testing"

// Functions that build a map in a loop, often along with a list.
const builtMapSource = `package pay

type Item struct {
	ID    int
	Kind  string
	Price int
}

func IndexByID(items []Item) map[int]Item {
	m := make(map[int]Item, len(items))
	for _, it := range items {
		m[it.ID] = it
	}
	return m
}

func Without(xs, ys []int) []int {
	drop := make(map[int]struct{})
	for _, y := range ys {
		drop[y] = struct{}{}
	}
	var out []int
	for _, x := range xs {
		if _, ok := drop[x]; ok {
			continue
		}
		out = append(out, x)
	}
	return out
}

func Common(xs, ys []int) []int {
	in := map[int]bool{}
	for _, x := range xs {
		in[x] = true
	}
	var out []int
	for _, y := range ys {
		if in[y] {
			out = append(out, y)
		}
	}
	return out
}

func Latest(items []Item) map[string]int {
	m := map[string]int{}
	for _, it := range items {
		m[it.Kind] = it.Price
	}
	return m
}

func Kinds(items []Item) map[string]int {
	m := map[string]int{}
	for i := range items {
		m[items[i].Kind]++
	}
	return m
}

func Dear(items []Item) map[string]int {
	m := map[string]int{}
	for _, it := range items {
		if it.Price > 100 {
			m[it.Kind]++
		}
	}
	return m
}

// Tally counts the items of a kind with and without a map.
func Tally(items []Item, k string) (int, int) {
	m := map[string]int{}
	for _, it := range items {
		m[it.Kind]++
	}
	n := 0
	for _, it := range items {
		if it.Kind == k {
			n++
		}
	}
	return m[k], n
}
func HasDup(xs []int) bool {
	seen := map[int]bool{}
	for _, x := range xs {
		if seen[x] {
			return true
		}
		seen[x] = true
	}
	return false
}
func Unique(xs []int) []int {
	seen := map[int]struct{}{}
	out := make([]int, 0, len(xs))
	for _, x := range xs {
		if _, ok := seen[x]; !ok {
			seen[x] = struct{}{}
			out = append(out, x)
		}
	}
	return out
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
func PairFor(xs []int, sum int) (int, int) {
	at := map[int]int{}
	for i, x := range xs {
		if j, ok := at[sum-x]; ok {
			return j, i
		}
		at[x] = i
	}
	return -1, -1
}
`

const builtMapTests = `package pay

func RuleByID(items []Item, id int) bool {
	it, ok := IndexByID(items)[id]
	return !ok || it.ID == id
}
func RuleByIDHas(items []Item, i int) bool {
	if i < 0 || i >= len(items) {
		return true
	}
	_, ok := IndexByID(items)[items[i].ID]
	return ok
}
func RuleLastWins(items []Item) bool {
	if len(items) == 0 {
		return true
	}
	last := items[len(items)-1]
	return Latest(items)[last.Kind] == last.Price
}
func RuleKindsSeen(items []Item, i int) bool {
	return i < 0 || i >= len(items) || Kinds(items)[items[i].Kind] >= 1
}
func RuleTally(items []Item, k string) bool {
	a, b := Tally(items, k)
	return a == b
}
func RuleDearFewer(items []Item, k string) bool { return Dear(items)[k] <= len(items) }
func RuleHasDup(xs []int, i, j int) bool {
	return i < 0 || j <= i || j >= len(xs) || xs[i] != xs[j] || HasDup(xs)
}
func RulePairFor(xs []int, sum int) bool {
	i, j := PairFor(xs, sum)
	return i < 0 || xs[i]+xs[j] == sum
}

func RuleFalseFirstWins(items []Item) bool {
	if len(items) == 0 {
		return true
	}
	return Latest(items)[items[0].Kind] == items[0].Price
}
func RuleFalseOneOfAKind(items []Item, k string) bool { return Kinds(items)[k] <= 1 }
func RuleFalseTally(items []Item, k string) bool {
	a, b := Tally(items, k)
	return a > b
}
func RuleFalseHasDup(xs []int) bool { return HasDup(xs) == (len(xs) > 2) }
`

const builtListTests = `package pay

func RuleWithoutDrops(xs, ys []int, i, j int) bool {
	d := Without(xs, ys)
	return i < 0 || j < 0 || i >= len(d) || j >= len(ys) || d[i] != ys[j]
}
func RuleWithoutKeeps(xs, ys []int, i int) bool {
	if i < 0 || i >= len(xs) {
		return true
	}
	for _, y := range ys {
		if y == xs[i] {
			return true
		}
	}
	for _, x := range Without(xs, ys) {
		if x == xs[i] {
			return true
		}
	}
	return false
}
func RuleCommonFromFirst(xs, ys []int, i int) bool {
	both := Common(xs, ys)
	if i < 0 || i >= len(both) {
		return true
	}
	for _, x := range xs {
		if x == both[i] {
			return true
		}
	}
	return false
}
func RuleUniqueOnce(xs []int, i, j int) bool {
	out := Unique(xs)
	return i < 0 || j <= i || j >= len(out) || out[i] != out[j]
}
func RuleUniqueKeeps(xs []int, i int) bool {
	if i < 0 || i >= len(xs) {
		return true
	}
	for _, x := range Unique(xs) {
		if x == xs[i] {
			return true
		}
	}
	return false
}
func RuleMergeSecond(a, b map[string]int, k string) bool {
	v, ok := b[k]
	return !ok || Merge(a, b)[k] == v
}
func RuleMergeFirst(a, b map[string]int, k string) bool {
	_, ok := b[k]
	return ok || Merge(a, b)[k] == a[k]
}

func RuleFalseWithoutNothing(xs, ys []int) bool { return len(Without(xs, ys)) == len(xs) }
func RuleFalseCommonAll(xs, ys []int) bool { return len(Common(xs, ys)) == len(ys) }
func RuleFalseUnique(xs []int) bool { return len(Unique(xs)) == len(xs) }
func RuleFalseMerge(a, b map[string]int, k string) bool { return Merge(a, b)[k] == a[k] }
`

func TestBuiltMapRules(t *testing.T) {
	proveRules(t, builtMapSource, builtMapTests, 12)
}

func TestBuiltListRules(t *testing.T) {
	proveRules(t, builtMapSource, builtListTests, 11)
}
