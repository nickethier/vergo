package x

// Loops that fill a map, or a list that the next statement sorts, and code that
// uses both maps afterwards. The conditions are in internal/core/order_writes.go.

import (
	"slices"
	"sort"
	"strings"
	"time"
)

type Item struct {
	Name string
	N    int
}

func build(ks []string, ns []int) map[string]int {
	m := map[string]int{}
	for i, k := range ks {
		if i < len(ns) {
			m[k] += ns[i]
		} else {
			m[k] = i
		}
	}
	return m
}

func SortedKeys(ks []string, ns []int) []string {
	m := build(ks, ns)
	keys := make([]string, len(m))
	i := 0
	for k := range m {
		keys[i] = k
		i++
	}
	sort.Strings(keys)
	return keys
}

func KeysCounter(ks []string) ([]string, int, bool) {
	m := map[string]any{}
	for i, k := range ks {
		m[k] = i
	}
	keys := make([]string, len(m))
	i := 0
	for k := range m {
		keys[i] = k
		i++
	}
	sort.Strings(keys)
	return keys, i, keys == nil
}

func ValuesPlaced(ks []string, ns []int) ([]int, int) {
	m := map[string]int{}
	for i, k := range ks {
		if i < len(ns) {
			m[k] = ns[i]
		}
	}
	vals := make([]int, len(m))
	i := 0
	for _, v := range m {
		vals[i] = v
		i++
	}
	slices.Sort(vals)
	return vals, i
}

func Filtered(ks []string, ns []int) []string {
	m := map[string]int{}
	for i, k := range ks {
		if i < len(ns) {
			m[k] = ns[i]
		}
	}
	keys := make([]string, len(m)+1)
	i := 1
	for k, v := range m {
		if v > 0 {
			keys[i] = k
			i++
		}
	}
	sort.Strings(keys)
	return keys
}

func NoRoom(ks []string) []string {
	m := map[string]bool{}
	for _, k := range ks {
		m[k] = true
	}
	keys := make([]string, 2)
	i := 0
	for k := range m {
		keys[i] = k + "!"
		i++
	}
	sort.Strings(keys)
	return keys
}

func Appended(ks []string, ns []int) []string {
	m := map[string]int{}
	for i, k := range ks {
		if i < len(ns) {
			m[k] = ns[i]
		}
	}
	out := []string{"z"}
	for k, v := range m {
		if v != 0 {
			out = append(out, strings.ToUpper(k), k)
		}
	}
	sort.Strings(out)
	return out
}

func Collide(ks []string) (int, bool, int) {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i + 1
	}
	seen := map[string]bool{}
	sum := map[string]int{}
	for k, v := range m {
		seen[strings.ToLower(k)] = true
		sum[strings.ToLower(k)] += v
	}
	return sum["a"], seen["b"], len(seen)
}

func Kinds(ks []string) (string, int, bool, bool) {
	m := map[string]string{}
	for _, k := range ks {
		m[k] = k + k
	}
	out := map[string]any{"b": 7, "t": true}
	for k, v := range m {
		out[k] = v
	}
	s, ok := out["a"].(string)
	n, isInt := out["b"].(int)
	return s, n, ok, isInt
}

func Structs(ks []string) (int, string, int) {
	m := map[string]Item{}
	for i, k := range ks {
		m[k] = Item{k, i}
	}
	out := map[string]Item{"a": {"old", -1}}
	for k, v := range m {
		if v.N > 0 {
			out[k] = Item{Name: v.Name + "?", N: v.N * 2}
		}
	}
	x := out["a"]
	return x.N, x.Name, len(out)
}

func TwoMaps(as, bs []string) (int, int, bool) {
	a, b := map[string]int{}, map[string]int{}
	for i, k := range as {
		a[k] = i + 1
	}
	for i, k := range bs {
		b[k] = 10 * (i + 1)
	}
	c := map[string]int{}
	for k, v := range a {
		c[k] = v
	}
	for k, v := range b {
		if old, ok := c[k]; ok {
			c[k] = old + v
		} else {
			c[k] = v
		}
	}
	_, ok := c["b"]
	return c["a"], len(c), ok
}

func Missing(as, bs []string) []string {
	a, b := map[string]bool{}, map[string]bool{}
	for _, k := range as {
		a[k] = true
	}
	for _, k := range bs {
		b[k] = true
	}
	var out []string
	for k := range a {
		if !b[k] {
			out = append(out, k)
		}
	}
	sort.Strings(out)
	return out
}

func Between(ks []string) ([]string, int) {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	delete(m, "a")
	out := map[string]int{}
	for k, v := range m {
		out[k] = v
	}
	delete(out, "b")
	m["c"] = 100
	keys := make([]string, len(out))
	n := 0
	for k := range out {
		keys[n] = k
		n++
	}
	sort.Strings(keys)
	return keys, out["c"]
}

func Removes(ks []string) (int, bool) {
	drop := map[string]bool{}
	for _, k := range ks {
		drop[k] = len(k) > 1
	}
	out := map[string]int{"a": 1, "b": 2, "ab": 3}
	for k, v := range drop {
		if v {
			delete(out, k)
		} else {
			out[k] = 9
		}
	}
	_, ok := out["ab"]
	return len(out), ok
}

func Empty(ks []string) (int, []string, bool) {
	var none map[string]string
	m := map[string]string{}
	for k, v := range none {
		m[k] = v
	}
	keys := make([]string, len(m))
	i := 0
	for k := range m {
		keys[i] = k
		i++
	}
	sort.Strings(keys)
	return len(m), keys, keys == nil
}

func WrongTypes(key, val string) (int, bool, bool, bool, string) {
	m := make(map[string]any)
	m[key] = val
	i, ok := m[key].(int)
	if !ok {
		i = 4
	}
	b, ok := m[key].(bool)
	if ok {
		b = true
	}
	c, ok := m[key].([]byte)
	if !ok {
		c = nil
	}
	t, ok := m[key].(time.Time)
	if !ok {
		t = time.Time{}
	}
	s, _ := m["other"].(string)
	return i, b, c == nil, t.IsZero(), s
}

func LastWins(ks []string, x string) (string, bool, bool) {
	m := map[string]string{}
	for _, k := range ks {
		m[k] = "l" + k
	}
	m[x] = "one"
	m["a"] = "two"
	delete(m, "b")
	v, ok := m[x]
	_, b := m["b"]
	return v, ok, b
}

func Bytes(k string, data []byte, how int) (int, bool, bool) {
	m := map[string]any{}
	if how == 1 {
		m[k] = data
	} else if how == 2 {
		m[k] = string(data)
	}
	b, ok := m[k].([]byte)
	return len(b), ok, m[k] == nil
}

func IntKeys(ns []int) []int {
	m := map[int]int{}
	for i, n := range ns {
		m[n] = i
	}
	out := map[int]int{}
	for k, v := range m {
		if k == 0 {
			continue
		}
		out[k] = v + k
	}
	vals := make([]int, 0, len(out))
	for _, v := range out {
		vals = append(vals, v*2)
	}
	sort.Ints(vals)
	return vals
}

type Shelf struct{ Lots map[string]int }

func merge(a, b map[string]int) map[string]int {
	out := make(map[string]int, len(a))
	for k, v := range a {
		out[k] = v
	}
	for k, v := range b {
		out[k] = v
	}
	return out
}

func Merged(as, bs []string) (int, int, int) {
	a, b := map[string]int{}, map[string]int{}
	for i, k := range as {
		a[k] = i
	}
	for i, k := range bs {
		b[k] = -i
	}
	c := merge(a, b)
	d := merge(c, a)
	return c["a"], d["a"], len(d)
}

func sortedOf(m map[string]int) []string {
	keys := make([]string, len(m))
	i := 0
	for k := range m {
		keys[i] = k
		i++
	}
	sort.Strings(keys)
	return keys
}

func Joined(ks []string) (string, bool) {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	return strings.Join(sortedOf(m), ","), slices.Equal(sortedOf(m), sortedOf(m))
}

func Later(ks []string) (int, int, []string) {
	m := map[string]int{}
	out := map[string]int{}
	var keys []string
	for _, k := range ks {
		m[k]++
		for q, n := range m {
			out[q] = n
		}
		if len(k) == 0 {
			clear(m)
		}
	}
	for q := range out {
		keys = append(keys, q)
	}
	slices.Sort(keys)
	return len(out), out["a"], keys
}

func Asserted(ks []string) (int, int) {
	m := map[string]any{}
	for i, k := range ks {
		if i%3 == 0 {
			m[k] = i
		} else if i%3 == 1 {
			m[k] = k
		} else {
			m[k] = nil
		}
	}
	out := map[string]any{}
	total := 0
	for k, v := range m {
		n, ok := v.(int)
		if ok {
			total += n
			out[k] = n * 2
			continue
		}
		out[k] = v
	}
	a, _ := out["a"].(int)
	return total, a
}

func PlacedValues(ks []string, ns []int) ([]int, int) {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = 0
		if i < len(ns) {
			m[k] = ns[i]
		}
	}
	vals := make([]int, len(m))
	i := 0
	for k, v := range m {
		vals[i] = v + len(k)
		i++
	}
	sort.Ints(vals)
	return vals, i
}

func Shelved(ks []string) int {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	out := map[string]int{}
	for k, v := range m {
		out[k] = v
	}
	s := Shelf{out}
	return s.Lots["a"] + len(s.Lots)
}

func NilTarget(ks []string) int {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	var out map[string]int
	for k, v := range m {
		out[k] = v
	}
	return len(out)
}

func total(m map[string]int) int {
	n := 0
	for _, v := range m {
		n += v
	}
	return n
}

func most(m map[string]int, least int) bool {
	for _, v := range m {
		if v < least {
			return false
		}
	}
	return true
}

func over(m map[string]int, max int) map[string]int {
	out := map[string]int{}
	for k, v := range m {
		if v > max {
			out[k] = v - max
		}
	}
	return out
}

func names(m map[string]int) []string {
	var out []string
	for k, v := range m {
		if v > 0 {
			out = append(out, k)
		}
	}
	sort.Strings(out)
	return out
}

func Totals(ks []string, max int) (int, int, int, []string) {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i - 1
	}
	o := over(m, max)
	return total(m), total(o), total(m) - total(over(m, 0)), names(o)
}

func Again(ks []string, least int) (bool, bool) {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	a := most(m, least)
	m["z"] = -5
	return a, most(m, least)
}

// refused
func SharedLists(ks []string) ([]string, []string) {
	m := map[string][]string{}
	for _, k := range ks {
		m["a"] = append(m["a"], k)
	}
	out := map[string][]string{}
	for k, v := range m {
		out[k] = v
	}
	out["a"] = append(out["a"], "x")
	m["a"] = append(m["a"], "y")
	return out["a"], m["a"]
}

func SharedPlain(ks []string) ([]string, []string) {
	m := map[string][]string{}
	for _, k := range ks {
		m["a"] = append(m["a"], k)
	}
	out := map[string][]string{}
	for k, v := range m {
		out[k] = v
	}
	return out["a"], m["a"]
}

func SharedAny(data []byte, n int) (int, int) {
	m := map[string]any{}
	buf := append([]byte(nil), data...)
	buf = append(buf, 1)
	m["a"] = buf
	out := map[string]any{}
	for k, v := range m {
		out[k] = v
	}
	x, _ := out["a"].([]byte)
	y, _ := m["a"].([]byte)
	x = append(x, 2)
	y = append(y, 3)
	return int(x[len(x)-1]), int(y[len(y)-1])
}

func StoredAny(data []byte) int {
	m := map[string]any{}
	buf := append([]byte(nil), data...)
	buf = append(buf, 1)
	m["a"] = buf
	x, _ := m["a"].([]byte)
	x[0] = 9
	return int(buf[0])
}

func AppendedAny(data []byte) (int, int) {
	m := map[string]any{}
	buf := append([]byte(nil), data...)
	buf = append(buf, 1)
	m["a"] = buf
	x, _ := m["a"].([]byte)
	x = append(x, 5)
	buf = append(buf, 6)
	return int(x[len(x)-1]), int(buf[len(buf)-1])
}

func ListOfLists(ks []string) (int, []string) {
	m := map[string][]string{}
	for _, k := range ks {
		m[k] = append(m[k], k)
	}
	size := map[string]int{}
	for k, v := range m {
		size[k] = len(v)
	}
	keys := make([]string, len(size))
	i := 0
	for k := range size {
		keys[i] = k
		i++
	}
	sort.Strings(keys)
	return size["a"], keys
}

func PlacedParts(ks []string) ([]string, []string) {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	all := make([]string, 12)
	part := all[2:10]
	i := 0
	for k := range m {
		part[i] = k
		i++
	}
	sort.Strings(part)
	return all, part
}

func AppendedOver(ks []string) ([]string, []string) {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	all := []string{"p", "q", "r", "s", "t"}
	part := all[:1]
	for k := range m {
		part = append(part, k)
	}
	sort.Strings(part)
	return all, part
}

func TwoSorts(ks []string) ([]string, []int, int) {
	m := map[string]int{}
	for i, k := range ks {
		m[k] = i
	}
	var a []string
	b := make([]int, len(ks))
	n := 0
	for k, v := range m {
		a = append(a, k)
		b[n] = v
		n++
	}
	sort.Strings(a)
	sort.Ints(b)
	return a, b, n
}

func Held(ks []string, k string, b []byte) (bool, bool, int) {
	m := map[string]any{}
	for _, x := range ks {
		m[x] = x
	}
	m[k] = b
	c, ok := m[k].([]byte)
	return c == nil, ok, len(c)
}

func NotHeld(ks []string, k string) (bool, bool) {
	m := map[string]any{}
	for _, x := range ks {
		m[x] = []byte(x)
	}
	c, ok := m[k].([]byte)
	return c == nil, ok
}
