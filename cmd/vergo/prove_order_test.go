package main

import "testing"

// Rules and functions that fill a map in a loop and then loop over it.
const orderSource = `package pay

import (
	"sort"
	"strings"
)

type Entry struct {
	Name string
	N    int
}

func Names(m map[string]int) []string {
	keys := make([]string, len(m))
	i := 0
	for k := range m {
		keys[i] = k
		i++
	}
	sort.Strings(keys)
	return keys
}

func Over(m map[string]int, max int) map[string]int {
	out := map[string]int{}
	for k, v := range m {
		if v > max {
			out[k] = v - max
		}
	}
	return out
}

func Lowered(m map[string]int) map[string]bool {
	out := map[string]bool{}
	for k := range m {
		out[strings.ToLower(k)] = true
	}
	return out
}
`

const orderTests = `package pay

import (
	"sort"
	"time"
)

func RuleOtherTypes(key, val string) bool {
	m := make(map[string]any)
	var none map[string]string
	for k, v := range none {
		m[k] = v
	}
	m[key] = val
	i, ok := m[key].(int)
	if !ok {
		i = 0
	}
	c, ok := m[key].([]byte)
	if !ok {
		c = nil
	}
	t, ok := m[key].(time.Time)
	if !ok {
		t = time.Time{}
	}
	return i == 0 && c == nil && t.IsZero()
}

func RuleFalseOtherTypes(key, val, other string) bool {
	m := make(map[string]any)
	m[key] = val
	_, ok := m[other].(string)
	return ok
}

func RuleFalseNoTypes(ms map[string]string, key string) bool {
	m := make(map[string]any)
	for k, v := range ms {
		m[k] = v
	}
	_, ok := m[key].(string)
	return !ok
}

func RuleKeys(values map[string]string, i int) bool {
	m := make(map[string]string)
	for k, v := range values {
		m[k] = v
	}
	keys := make([]string, len(m))
	j := 0
	for key := range m {
		keys[j] = key
		j++
	}
	sort.Strings(keys)
	if len(keys) != len(values) || j != len(keys) {
		return false
	}
	return i < 0 || i >= len(keys)-1 || keys[i] < keys[i+1]
}

func RuleFalseKeys(values map[string]string, x string) bool {
	m := map[string]string{x: x}
	for k, v := range values {
		m[k] = v
	}
	keys := make([]string, len(m))
	j := 0
	for key := range m {
		keys[j] = key
		j++
	}
	sort.Strings(keys)
	return len(keys) == len(values)
}

func RuleFalseLastKey(values map[string]string) bool {
	m := map[string]string{"a": ""}
	for k, v := range values {
		m[k] = v
	}
	keys := make([]string, len(m))
	j := 0
	for key := range m {
		keys[j] = key
		j++
	}
	sort.Strings(keys)
	return keys[0] == "a"
}

func RuleFilled(a, b string, n int) bool {
	from := map[string]any{a: n, b: b}
	to := map[string]any{"z": true}
	for k, v := range from {
		to[k] = v
	}
	x, ok := to[a].(int)
	return a == b || ok && x == n
}

func RuleFalseFilled(a, b string, n int) bool {
	from := map[string]any{a: n}
	to := map[string]any{b: true}
	for k, v := range from {
		to[k] = v
	}
	x, ok := to[b].(bool)
	return ok && x
}

func RuleLaterWrite(a string, n int) bool {
	from := map[string]int{a: n}
	to := map[string]int{}
	for k, v := range from {
		to[k] = v
	}
	from[a] = n + 1
	delete(from, a)
	_, ok := from[a]
	return to[a] == n && !ok
}

func RuleFalseLaterWrite(a string, n int) bool {
	from := map[string]int{a: n}
	to := map[string]int{}
	for k, v := range from {
		to[k] = v
	}
	from[a] = 7
	return to[a] == 7
}

func RuleEntries(m map[string]Entry, k string) bool {
	to := map[string]Entry{}
	for k, v := range m {
		to[k] = v
	}
	return to[k].N == m[k].N
}

func RuleOver(m map[string]int, max int, k string) bool {
	v, ok := Over(m, max)[k]
	return !ok || v == m[k]-max && m[k] > max
}

func RuleFalseOver(m map[string]int, max int, k string) bool {
	return Over(Over(m, max), max)[k] == Over(m, max)[k]
}

func RuleFalseNames(m map[string]int, max int) bool {
	return len(Names(Over(m, max))) == len(Names(m))
}

func RuleFalseLowered(m map[string]int) bool { return len(Lowered(m)) == len(m) }
`

func TestOrderFreeRules(t *testing.T) {
	proveRules(t, orderSource, orderTests, 15)
}
