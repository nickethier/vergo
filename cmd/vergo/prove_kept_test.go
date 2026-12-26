package main

import "testing"

const keptSource = `package pay

func UpTo(prices []int, limit int) []int {
	var kept []int
	for _, x := range prices {
		if x <= limit {
			kept = append(kept, x)
		}
	}
	return kept
}

type Item struct {
	Name string
	Qty  int
}

func InStock(items []Item) []Item {
	out := make([]Item, 0, len(items))
	for _, it := range items {
		if it.Qty == 0 {
			continue
		}
		out = append(out, it)
	}
	return out
}

func Names(items []Item) []string {
	var out []string
	for _, it := range items {
		if it.Name != "" && it.Qty > 0 {
			out = append(out, it.Name)
		}
	}
	return out
}

func Clamped(xs []int) []int {
	var out []int
	for _, x := range xs {
		if x > 100 {
			out = append(out, 100)
		} else if x >= 0 {
			out = append(out, x)
		}
	}
	return out
}
`

const keptTests = `package pay

func RuleUpTo(prices []int, limit int) bool {
	for _, p := range UpTo(prices, limit) {
		if p > limit {
			return false
		}
	}
	return true
}
func RuleUpToAt(prices []int, limit, i int) bool {
	kept := UpTo(prices, limit)
	return i < 0 || i >= len(kept) || kept[i] <= limit
}
func RuleInStock(items []Item) bool {
	for _, it := range InStock(items) {
		if it.Qty == 0 {
			return false
		}
	}
	return true
}
func RuleNames(items []Item) bool {
	for _, n := range Names(items) {
		if n == "" {
			return false
		}
	}
	return true
}
func RuleClamped(xs []int) bool {
	for _, x := range Clamped(xs) {
		if x < 0 || x > 100 {
			return false
		}
	}
	return true
}
func RuleFalseBelow(prices []int, limit int) bool {
	for _, p := range UpTo(prices, limit) {
		if p >= limit {
			return false
		}
	}
	return true
}
func RuleFalseStock(items []Item) bool {
	for _, it := range InStock(items) {
		if it.Qty < 0 {
			return false
		}
	}
	return true
}
`

// A function that keeps some elements of its argument says something about each
// element of its result.
func TestKeptElementRules(t *testing.T) {
	proveRules(t, keptSource, keptTests, 7)
}

const nestedSource = `package pay

import "strings"

func Base(s string) string {
	if i := strings.LastIndexByte(s, '/'); i >= 0 {
		return s[i+1:]
	}
	return s
}

func Host(s string) string {
	if i := strings.IndexByte(s, ':'); i >= 0 {
		return s[:i]
	}
	return s
}

func User(s string) string {
	_, rest, _ := strings.Cut(s, "@")
	return rest
}
`

const nestedTests = `package pay

import "strings"

func RuleBaseClean(s string) bool { return !strings.Contains(Base(s), "/") }
func RuleBaseTwice(s string) bool { return Base(Base(s)) == Base(s) }
func RuleHostClean(s string) bool { return !strings.Contains(Host(s), ":") }
func RuleHostTwice(s string) bool { return Host(Host(s)) == Host(s) }
func RuleHostBase(s string) bool  { return strings.IndexByte(Host(s), ':') < 0 }
func RuleFalseUser(s string) bool { return !strings.Contains(User(s), "@") }
`

// These rules search the result of another search.
func TestNestedSearchRules(t *testing.T) {
	proveRules(t, nestedSource, nestedTests, 6)
}

const convertedSource = `package pay

type User struct {
	Name string
	Age  int
}

func Copy(prices []int) []int {
	var out []int
	for _, p := range prices {
		out = append(out, p)
	}
	return out
}

func Names(us []User) []string {
	out := make([]string, 0, len(us))
	for _, u := range us {
		out = append(out, u.Name)
	}
	return out
}

func Capped(xs []int, most int) []int {
	var out []int
	for _, x := range xs {
		if x > most {
			out = append(out, most)
		} else {
			out = append(out, x)
		}
	}
	return out
}
`

const convertedTests = `package pay

func RuleCopy(prices []int, i int) bool {
	out := Copy(prices)
	return i < 0 || i >= len(prices) || out[i] == prices[i]
}
func RuleNames(us []User, i int) bool {
	out := Names(us)
	return len(out) == len(us) && (i < 0 || i >= len(us) || out[i] == us[i].Name)
}
func RuleCapped(xs []int, most, i int) bool {
	out := Capped(xs, most)
	return i < 0 || i >= len(xs) || out[i] == min(xs[i], most)
}
func RuleCappedMost(xs []int, most int) bool {
	for _, x := range Capped(xs, most) {
		if x > most {
			return false
		}
	}
	return true
}
func RuleFalseCopy(prices []int, i int) bool {
	out := Copy(prices)
	return i < 1 || i >= len(prices) || out[i] == prices[i-1]
}
`

// A function that appends one element for each element of its argument gives a
// list with the same places.
func TestConvertedListRules(t *testing.T) {
	proveRules(t, convertedSource, convertedTests, 5)
}
