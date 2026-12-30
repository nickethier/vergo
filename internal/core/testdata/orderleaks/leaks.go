// Package leaks has loops over maps whose result depends on the order of the keys,
// or on writes that the model does not follow. Vergo refuses each exported function.
package leaks

import (
	"sort"
	"strings"
)

func mk(ks []string) map[string]int {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	return m
}

func same(m map[string]int) map[string]int { return m }

// The map of the loop grows.
func Grow(ks []string) int {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	for k, v := range m {
		m[k+"x"] = v
	}
	return len(m)
}

func GrowAlias(ks []string) int {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	b := m
	for k, v := range m {
		b[k+"x"] = v
	}
	return len(m)
}

func GrowAliasBack(ks []string) int {
	b := map[string]int{}
	for i, k := range ks {
		b[k] = i
	}
	m := b
	for k, v := range m {
		b[k+"x"] = v
	}
	return len(m)
}

func GrowSame(ks []string) int {
	b := map[string]int{}
	for i, k := range ks {
		b[k] = i
	}
	for k := range same(b) {
		b[k+"x"] = 1
	}
	return len(b)
}

func DeleteOther(ks []string) int {
	m := mk(ks)
	b := map[string]int{"a": 1}
	n := b
	for k := range n {
		delete(b, k+"x")
	}
	return len(b) + len(m)
}

// Keys collide, and the last one wins.
func Lower(ks []string) int {
	m := mk(ks)
	out := map[string]int{}
	for k, v := range m {
		out[strings.ToLower(k)] = v
	}
	return out["a"]
}

func Invert(ks []string) string {
	m := mk(ks)
	out := map[int]string{}
	for k := range m {
		out[len(k)] = k
	}
	return out[1]
}

func TwoConstants(ks []string) int {
	m := mk(ks)
	out := map[string]int{}
	for k, v := range m {
		if v > 1 {
			out[strings.ToLower(k)] = 1
		} else {
			out[strings.ToLower(k)] = 2
		}
	}
	return out["a"]
}

func TwoTypes(ks []string) bool {
	m := mk(ks)
	out := map[string]any{}
	for k, v := range m {
		if v > 1 {
			out[strings.ToLower(k)] = 1
		} else {
			out[strings.ToLower(k)] = int64(1)
		}
	}
	_, ok := out["a"].(int)
	return ok
}

func AddAndSet(ks []string) int {
	m := mk(ks)
	out := map[string]int{}
	for k, v := range m {
		out[strings.ToLower(k)] += v
		out[k] = 5
	}
	return out["a"]
}

func ReadsOther(ks []string) int {
	m := mk(ks)
	out := map[string]int{}
	for k, v := range m {
		out[k] = v + out["a"]
	}
	return out["b"]
}

func ReadsLen(ks []string) int {
	m := mk(ks)
	out := map[string]int{}
	for k := range m {
		out[k] = len(out)
	}
	return out["b"]
}

func ReadsAlias(ks []string) int {
	m := mk(ks)
	out := map[string]int{}
	other := out
	for k, v := range m {
		out[k] = v + other["a"]
	}
	return out["b"]
}

func KeyChanges(ks []string) int {
	m := mk(ks)
	out := map[string]int{}
	for k, v := range m {
		k = strings.ToLower(k)
		out[k] = v
	}
	return out["a"]
}

func KeyShadow(ks []string) int {
	m := mk(ks)
	out := map[string]int{}
	for k, v := range m {
		k := strings.ToLower(k)
		out[k] = v
	}
	return out["a"]
}

func Leaves(ks []string) int {
	m := mk(ks)
	out := map[string]int{}
	for k, v := range m {
		if v == 1 {
			break
		}
		out[k] = v
	}
	return len(out)
}

func LeavesFound(ks []string) (int, bool) {
	m := mk(ks)
	out := map[string]int{}
	found := false
	for k, v := range m {
		out[k] = v
		if v == 1 {
			found = true
			break
		}
	}
	return len(out), found
}

// The list is not sorted, or not all of it, or too late.
func NotSorted(ks []string) []string {
	m := mk(ks)
	keys := make([]string, len(m))
	i := 0
	for k := range m {
		keys[i] = k
		i++
	}
	return keys
}

func SortedLate(ks []string) string {
	m := mk(ks)
	keys := make([]string, len(m))
	i := 0
	for k := range m {
		keys[i] = k
		i++
	}
	if len(keys) == 0 {
		return ""
	}
	first := keys[0]
	sort.Strings(keys)
	return first
}

func SortedPart(ks []string) []string {
	m := mk(ks)
	keys := make([]string, len(m))
	i := 0
	for k := range m {
		keys[i] = k
		i++
	}
	sort.Strings(keys[:i/2])
	return keys
}

func SortedByLength(ks []string) []string {
	m := mk(ks)
	keys := make([]string, len(m))
	i := 0
	for k := range m {
		keys[i] = k
		i++
	}
	sort.Slice(keys, func(a, b int) bool { return len(keys[a]) < len(keys[b]) })
	return keys
}

func SamePlace(ks []string) []string {
	m := mk(ks)
	keys := make([]string, 3)
	i := 0
	for k := range m {
		keys[i] = k
	}
	sort.Strings(keys)
	return keys
}

func Skips(ks []string) []string {
	m := mk(ks)
	keys := []string{"a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l"}
	i := 0
	for k, v := range m {
		if v > 1 {
			i += 2
		}
		keys[i] = k
		i++
	}
	sort.Strings(keys)
	return keys
}

func TwoCounters(ks []string) []string {
	m := mk(ks)
	keys := make([]string, 20)
	i, j := 0, 0
	for k, v := range m {
		if v > 1 {
			keys[i] = k
			i++
		} else {
			keys[j] = k
			j++
		}
	}
	sort.Strings(keys)
	return keys
}

func Wraps(ks []string) []string {
	m := mk(ks)
	keys := make([]string, 256)
	i := uint8(254)
	for k := range m {
		keys[i] = k
		i++
	}
	sort.Strings(keys)
	return keys
}

func ReadsBack(ks []string) (int, []string) {
	m := mk(ks)
	keys := make([]string, len(m))
	i, n := 0, 0
	for k := range m {
		keys[i] = k
		i++
		n += i * len(k)
	}
	sort.Strings(keys)
	return n, keys
}

func OneSorted(ks []string) ([]string, []string) {
	m := mk(ks)
	var a, b []string
	for k := range m {
		a = append(a, k)
		b = append(b, k)
	}
	sort.Strings(a)
	return a, b
}

func Prefix(ks []string) []string {
	m := mk(ks)
	keys := make([]string, 1)
	for k := range m {
		if len(keys) > 2 {
			continue
		}
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

func FloatSum(ks []string) float64 {
	m := mk(ks)
	out := map[string]float64{}
	for k, v := range m {
		out[strings.ToLower(k)] += float64(v) * 0.1
	}
	return out["a"]
}

func Texts(ks []string) string {
	m := mk(ks)
	out := map[string]string{}
	for k := range m {
		out[strings.ToLower(k)] += k
	}
	return out["a"]
}

type box struct{ m map[string]int }

func ThroughBox(ks []string) int {
	m := mk(ks)
	out := map[string]int{}
	b := box{out}
	for k, v := range m {
		out[k] = v + b.m["a"]
	}
	return out["b"]
}

func Closure(ks []string) int {
	m := mk(ks)
	out := map[string]int{}
	get := func() int { return out["a"] }
	for k, v := range m {
		out[k] = v + get()
	}
	return out["b"]
}

func AppendAndPlace(ks []string) []string {
	m := mk(ks)
	keys := make([]string, 9)
	i := 0
	for k, v := range m {
		if v == 0 {
			keys = append(keys, k)
		} else {
			keys[i] = k
			i++
		}
	}
	sort.Strings(keys)
	return keys
}

func NaNKeys(xs []float64) int {
	m := map[float64]int{}
	for i, x := range xs {
		m[x] = i
	}
	out := map[float64]int{}
	for k, v := range m {
		out[k] = v
	}
	return len(out)
}

func first(m map[string]int) string {
	for k := range m {
		return k
	}
	return ""
}

func lastValue(m map[string]int) int {
	n := 0
	for _, v := range m {
		n = v
	}
	return n
}

func FirstOf(ks []string) string { return first(mk(ks)) }

func LastOf(ks []string) int { return lastValue(mk(ks)) }

func alternate(m map[string]int) int {
	n := 0
	for _, v := range m {
		n = v - n
	}
	return n
}

func Alternate(ks []string) int { return alternate(mk(ks)) }

func unsorted(m map[string]int) []string {
	var out []string
	for k := range m {
		out = append(out, k)
	}
	return out
}

func SortedCopy(ks []string) []string {
	xs := unsorted(mk(ks))
	sort.Strings(xs)
	return xs
}
