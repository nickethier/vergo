package steps

import (
	"encoding/json"
	"fmt"
	"strconv"
	"testing"
)

type row struct {
	Name    string
	In, Out []string // Strings as "s" and hexadecimal bytes, others as written in Go.
	Panic   bool
}

// TestNativeSteps prints compiled Go observations for the differential test in
// internal/core.
func TestNativeSteps(t *testing.T) {
	words := func(values []any) (out []string) {
		for _, v := range values {
			if s, ok := v.(string); ok {
				out = append(out, fmt.Sprintf("s%x", s))
			} else {
				out = append(out, fmt.Sprint(v))
			}
		}
		return out
	}
	show := func(name string, f func() any, in ...any) {
		r := row{Name: name, In: words(in)}
		func() {
			defer func() { r.Panic = recover() != nil }()
			r.Out = words([]any{f()})
		}()
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("steps/%d %s\n", strconv.IntSize, data)
	}
	for _, n := range []uint16{0, 1, 7, 100, 999} {
		for _, d := range []uint16{0, 3, 10, 999} {
			show("Divisions", func() any { return Divisions(n, d) }, n, d)
		}
	}
	for _, s := range []string{"", ",", "a", "a,b", ",a,", "a,\xff,\x00b", ",,,", "abab", "ababa", "aaa"} {
		show("LastField", func() any { return LastField(s) }, s)
		for _, unit := range []string{"", "a", "ab", ","} {
			show("Repeats", func() any { return Repeats(s, unit) }, s, unit)
		}
		for _, n := range []int{-1, 0, 1, 2, 4} {
			show("Slope", func() any { return Slope(s, n) }, s, n)
			show("Unwrap", func() any { return Unwrap(s, ',', n) }, s, byte(','), n)
			show("Unwrap", func() any { return Unwrap(s, 'a', n) }, s, byte('a'), n)
		}
	}
	for _, s := range []string{"", "a", "b\xff"} {
		for _, n := range []int{-1, 0, 1, 4} {
			show("Quoted", func() any { return Quoted(s, n) }, s, n)
			for _, by := range []int{-2, 0, 2} {
				show("Costs", func() any { return Costs(s, n, by) }, s, n, by)
			}
		}
	}
}
