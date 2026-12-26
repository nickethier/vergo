// Package catalog has tables with slices, copies of maps and sorted keys.
package catalog

import (
	"maps"
	"slices"
	"sort"
)

type Role string

type State int

const (
	New State = iota
	Paid
	Shipped
)

type Plan struct {
	Name     string
	Max      int
	Features []string
}

type Step struct{ From, To State }

var (
	grants  = map[Role][]string{"a": {"r", "w"}, "b": {"r"}, "": nil}
	next    = map[State][]State{New: {Paid, Shipped}, Paid: {Shipped}}
	byIndex = [...][]State{New: {Paid}, Paid: {Shipped}, Shipped: nil}
	rows    = [][]string{{"a"}, {"b", ""}}
	nested  = map[State]map[State]bool{New: {Paid: true, Shipped: false}, Paid: {Shipped: true}, Shipped: nil}
	plans   = map[string]Plan{"a": {"A", 1, []string{"x"}}, "b": {"B", 10, []string{"x", "b"}}}
	steps   = map[Step]int{{New, Paid}: 1, {New, Shipped}: 5, {Paid, Shipped}: 2}
	words   = map[string]string{"a": "x", "b": "y"}
)

func Can(r Role, a string) bool { return slices.Contains(grants[r], a) }

func Granted(r Role, a string) (int, bool) {
	xs, ok := grants[r]
	for i, x := range xs {
		if x == a {
			return i, ok
		}
	}
	return -len(xs) - 1, ok
}

func After(s State, i int) State { return next[s][i] }

func At(s, to State) bool { return slices.Contains(byIndex[s], to) }

func Row(i, j int) string { return rows[i][j] }

func Moves(a, b State) (bool, bool) {
	yes, ok := nested[a][b]
	return yes, ok
}

func Feature(p, f string) (int, bool) {
	plan, ok := plans[p]
	if !ok {
		return -1, false
	}
	plan.Max += len(plan.Features)
	return plan.Max, slices.Contains(plan.Features, f)
}

func Cost(from, to State) (int, bool) {
	n, ok := steps[Step{from, to}]
	return n, ok
}

func Reversed(s Step) int { return steps[Step{s.To, s.From}] - steps[s] }

func Granting(roles []Role, a string) int {
	n := 0
	for _, r := range roles {
		if slices.Contains(grants[r], a) {
			n++
		}
	}
	return n
}

func Extended(r Role, a string) []string { return append(slices.Clone(grants[r]), a) }

type Order struct {
	State State
	Moved int
}

func (o *Order) Move(to State) bool {
	if !slices.Contains(next[o.State], to) {
		return false
	}
	o.State = to
	o.Moved++
	return true
}

func Moved(from, to State) (State, int, bool) {
	o := Order{State: from}
	ok := o.Move(to)
	return o.State, o.Moved, ok
}

func Keys(m map[string]int) []string { return slices.Sorted(maps.Keys(m)) }

func Values(m map[string]int) []int { return slices.Sorted(maps.Values(m)) }

func Collected(m map[string]int) []string {
	keys := slices.Collect(maps.Keys(m))
	slices.Sort(keys)
	return keys
}

func ByHand(m map[string]int) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

func ValuesByHand(m map[string]int, first int) []int {
	list := []int{first}
	for _, v := range m {
		list = append(list, v)
	}
	sort.Ints(list)
	return list
}

func OwnKeys(xs []string) []string {
	seen := map[string]bool{}
	for _, x := range xs {
		seen[x] = true
	}
	return slices.Sorted(maps.Keys(seen))
}

func OwnValues(xs []string) []int {
	last := map[string]int{}
	for i, x := range xs {
		last[x] = i
	}
	return slices.Sorted(maps.Values(last))
}

func InOrder(m map[string]int) int {
	n := 0
	for i, k := range slices.Sorted(maps.Keys(m)) {
		n = 10*n + i + m[k]
	}
	return n
}

func Total(m map[string]int) int {
	n := 0
	for v := range maps.Values(m) {
		n += v
	}
	return n
}

func Weights(m map[string]int) int {
	n := 0
	for k, v := range maps.All(m) {
		n += len(k) * v
	}
	return n
}

func Lengths(xs []string) int {
	n := 0
	for x := range slices.Values(xs) {
		n = 3*n + len(x)
	}
	return n
}

func TableKeys() []string { return slices.Sorted(maps.Keys(words)) }

func Merge(a, b map[string]int) map[string]int {
	out := maps.Clone(a)
	if out == nil {
		out = make(map[string]int, len(b))
	}
	for k, v := range b {
		out[k] = v
	}
	return out
}

func Copies(a, b map[string]int) map[string]int {
	out := make(map[string]int, len(a)+len(b))
	maps.Copy(out, a)
	maps.Copy(out, b)
	return out
}

func Same(a map[string]int) map[string]int { return maps.Clone(a) }

func Without(a map[string]int, k string) map[string]int {
	out := maps.Clone(a)
	delete(out, k)
	return out
}

func Words(k, v string) map[string]string {
	out := maps.Clone(words)
	out[k] = v
	return out
}

// Before clones a map that it changes afterwards.
func Before(k string, v int) (int, int, int) {
	m := map[string]int{"a": 1}
	old := maps.Clone(m)
	m[k] = v
	old["b"]++
	return old[k], m[k], len(old) + 10*len(m)
}

func Twice(a map[string]int, k string) (int, int) {
	first := map[string]int{k: 1}
	maps.Copy(first, a)
	second := map[string]int{"b": 7}
	maps.Copy(second, first)
	second[k]--
	return first[k], second[k] + 100*len(second)
}

func EachCopy(xs []string, a map[string]int) int {
	n := 0
	for _, x := range xs {
		own := map[string]int{x: 1}
		maps.Copy(own, a)
		n = 7*n + own[x] + len(own)
	}
	return n
}

func Page[T any](xs []T, page, size int) []T {
	if page < 1 || size < 1 || page > 1000 {
		return nil
	}
	start := (page - 1) * size
	if start < 0 || start >= len(xs) {
		return nil
	}
	return xs[start:min(start+size, len(xs))]
}

func Filter[T any](xs []T, keep func(T) bool) []T {
	var out []T
	for _, x := range xs {
		if keep(x) {
			out = append(out, x)
		}
	}
	return out
}

func Long(xs []string, n int) []string {
	return Filter(xs, func(x string) bool { return len(x) >= n })
}

func KeysOf[K interface{ ~int | ~string }, V any](m map[K]V) []K { return slices.Sorted(maps.Keys(m)) }

func StateKeys(m map[State]string) []State { return KeysOf(m) }

// A clone in a field is nil if the argument is. Vergo has no model of that.
type Holder struct{ Items map[string]int }

func HeldClone(m map[string]int) bool {
	out := maps.Clone(m)
	h := Holder{Items: out}
	return h.Items == nil
}

func HeldCopy(m map[string]int) bool {
	out := map[string]int{}
	maps.Copy(out, m)
	h := Holder{Items: out}
	return h.Items == nil
}
