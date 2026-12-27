package tables

import (
	"maps"
	"slices"
	"sort"
)

// The clone of a nil map is nil. Each of these writes panics then, and a model
// cannot tell nil from an empty map.

func NilClone(m map[string]int) map[string]int {
	out := maps.Clone(m)
	out["a"] = 1
	return out
}

func NilCopy(m, other map[string]int) map[string]int {
	out := maps.Clone(m)
	maps.Copy(out, other)
	return out
}

func NilLater(m map[string]int, keys []string) map[string]int {
	out := maps.Clone(m)
	for _, key := range keys {
		out[key]++
	}
	return out
}

// The caller sees this write.
func CopyArgument(m map[string]int) { maps.Copy(m, map[string]int{"a": 1}) }

// Go visits a map in another order each time.

func OwnOrder(names []string) []string {
	seen := map[string]bool{}
	for _, name := range names {
		seen[name] = true
	}
	return slices.Collect(maps.Keys(seen))
}

func TwoOrders(m map[string]int) bool {
	return slices.Equal(slices.Collect(maps.Keys(m)), slices.Collect(maps.Keys(m)))
}

// Ties stay in the order of the visits.
func OwnTies(names []string) []string {
	seen := map[string]bool{}
	for _, name := range names {
		seen[name] = true
	}
	return slices.SortedFunc(maps.Keys(seen), func(a, b string) int { return len(a) - len(b) })
}

// 0 and -0 are tied, and so are two that are not numbers.
func Floats(m map[string]float64) []float64 { return slices.Sorted(maps.Values(m)) }

func Positive(m map[string]int) map[string]int {
	out := maps.Clone(m)
	maps.DeleteFunc(out, func(_ string, n int) bool { return n <= 0 })
	return out
}

var prices = map[string]int{"a": 1, "b": 2}

func Sum() int {
	sum := 0
	for _, price := range prices {
		sum += price
	}
	return sum
}

// Something else can write to a slice of each of these tables.

var returned = map[string][]int{"a": {1}}

func Return(key string) []int { return returned[key] }

func ReadReturned(key string, n int) bool { return slices.Contains(returned[key], n) }

var stored = map[string][]int{"a": {1, 2}}

func Store(key string) { stored[key][0] = 5 }

func ReadStored(key string, n int) bool { return slices.Contains(stored[key], n) }

var appended = map[string][]int{"a": {1, 2}}

// Append has room in the row, so it writes over the second element.
func Append(key string) []int { return append(appended[key][:1], 5) }

func ReadAppended(key string, n int) bool { return slices.Contains(appended[key], n) }

var passed = map[string][]int{"a": {2, 1}}

func Pass(key string) { sort.Ints(passed[key]) }

func ReadPassed(key string, i int) int { return passed[key][i] }

var copied = map[string]Plan{"a": {1, []string{"x"}}}

// Copy writes through a copy of the entry.
func Copy(key string) {
	plan := copied[key]
	plan.Features[0] = "y"
}

func ReadCopied(key, feature string) bool { return slices.Contains(copied[key].Features, feature) }

var generic = map[string][]int{"a": {1}}

func set[T any](xs []T, x T) { xs[0] = x }

func Generic(key string) { set(generic[key], 5) }

func ReadGeneric(key string, n int) bool { return slices.Contains(generic[key], n) }

var inner = map[string]map[string]int{"a": {"x": 1}}

func Inner(key string) { inner["a"][key] = 5 }

func ReadInner(key string) int { return inner["a"][key] + inner[key]["x"] }
