package functions

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

type row struct {
	Name    string
	In, Out []string // Strings as "s" and hexadecimal bytes, others as written in Go.
	Panic   bool
}

// TestNativeFunctions prints compiled Go observations for the differential test
// in internal/core.
func TestNativeFunctions(t *testing.T) {
	words := func(values []any) (out []string) {
		for _, v := range values {
			switch v := v.(type) {
			case string:
				out = append(out, fmt.Sprintf("s%x", v))
			case []byte:
				out = append(out, fmt.Sprintf("s%x", v))
			case error:
				out = append(out, "true")
			case nil:
				out = append(out, "false")
			default:
				out = append(out, fmt.Sprint(v))
			}
		}
		return out
	}
	show := func(name string, call func() []any, in ...any) {
		r := row{Name: name, In: words(in)}
		func() {
			defer func() { r.Panic = recover() != nil }()
			r.Out = words(call())
		}()
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("functions/%d %s\n", strconv.IntSize, data)
	}
	one := func(x any) []any { return []any{x} }
	texts := []string{"", "a", "local", " a ", "é\xff"}
	for _, a := range texts {
		show("Plain", func() []any { return one(Plain(a)) }, a)
		for _, b := range texts {
			show("Sentence", func() []any { return one(Sentence(a, b)) }, a, b)
			show("Host", func() []any { return one(Host(a, b)) }, a, b)
			show("Last", func() []any { return one(Last(a, b)) }, a, b)
		}
		for _, c := range []byte{' ', 'a', 0} {
			show("Trimmed", func() []any { return one(Trimmed(a, c)) }, a, c)
		}
		show("First", func() []any { b, err := First([]byte(a)); return []any{b, err} }, []byte(a))
	}
	numbers := []int{0, 1, -1, 7, -20, 1000, math.MaxInt, math.MinInt}
	for _, n := range numbers {
		show("Limit", func() []any { limit, region := Limit(n); return []any{limit, region} }, n)
		show("Order", func() []any { return one(Order(n)) }, n)
		show("Shared", func() []any { return one(Shared(n)) }, n)
		show("Late", func() []any { return one(Late(n)) }, n)
		show("Default", func() []any { a, b := Default(n); return []any{a, b} }, n)
		for _, s := range texts {
			show("Listed", func() []any { region, limit := Listed(s, n); return []any{region, limit} }, s, n)
			show("Valid", func() []any { return one(Valid(s, n)) }, s, n)
		}
		show("Again", func() []any { return one(Again(n)) }, n)
		show("Numbers", func() []any { return one(Numbers(n)) }, n)
		show("Kept", func() []any { return one(Kept(n)) }, n)
		show("Counted", func() []any { return one(Counted(n)) }, n)
		show("Hidden", func() []any { return one(Hidden(true, n)) }, true, n)
		show("Hidden", func() []any { return one(Hidden(false, n)) }, false, n)
		show("Chosen", func() []any { return one(Chosen(true, n)) }, true, n)
		show("Chosen", func() []any { return one(Chosen(false, n)) }, false, n)
		show("Absent", func() []any { return one(Absent(n)) }, n)
		show("Rebound", func() []any { return one(Rebound(n)) }, n)
		show("Searched", func() []any { return one(Searched(n)) }, n)
		show("Filled", func() []any { region, limit := Filled("ab", n); return []any{region, limit} }, "ab", n)
		for _, m := range []int{0, 3, -5} {
			show("Copied", func() []any { return one(Copied(n, m)) }, n, m)
			show("Wrapped", func() []any { return one(Wrapped(n, m)) }, n, m)
			show("Clamped", func() []any { return one(Clamped(n, m)) }, n, m)
			if n > 1000 || n < -1000 {
				continue // Lean's kernel takes long to multiply large numbers again and again.
			}
			show("Weighted", func() []any { return one(Weighted(n, m)) }, n, m)
			show("Twice", func() []any { return one(Twice(n, m)) }, n, m)
		}
	}
	for _, xs := range [][]int{{}, {4}, {-3, 0, 9, 9, 70000}} {
		show("Sum", func() []any { return one(Sum(xs)) }, xs)
		show("Highest", func() []any { best, found := Highest(xs); return []any{best, found} }, xs)
		show("Nested", func() []any { return one(Nested(xs)) }, xs)
		show("Passes", func() []any { return one(Passes(xs)) }, xs)
		for _, n := range []int{-4, 0, 4, 9, 80000} {
			show("Has", func() []any { return one(Has(xs, n)) }, xs, n)
			show("Discarded", func() []any { return one(Discarded(xs, n)) }, xs, n)
			show("Above", func() []any { return one(Above(xs, n)) }, xs, n)
			show("Even", func() []any { return one(Even(xs, n)) }, xs, n)
			show("Find", func() []any { return one(Find(xs, n)) }, xs, n)
			show("Pick", func() []any { return one(Pick(xs, n)) }, xs, n)
			show("Stepped", func() []any { return one(Stepped(xs, n)) }, xs, n)
			show("Collected", func() []any { return one(Collected(xs, n)) }, xs, n)
			show("Shifted", func() []any { return one(Shifted(xs, n)) }, xs, n)
		}
	}
}
