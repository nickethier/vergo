package versions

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

// TestNativeVersions prints compiled Go observations for the differential test in
// internal/core.
func TestNativeVersions(t *testing.T) {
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
			v := f()
			values, ok := v.([]any)
			if !ok {
				values = []any{v}
			}
			r.Out = words(values)
		}()
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("versions/%d %s\n", strconv.IntSize, data)
	}
	list := func(values ...any) any { return values }
	for _, s := range []string{"", ".", "1", "1.", ".2", "1.2", "10.25", "1.2.3", "1.x", "a.1", "1..2"} {
		show("Release", func() any {
			major, minor, ok := Release(s)
			return list(major, minor, ok)
		}, s)
	}
	for _, s := range []string{"", " ", "a", " a", "a ", "  ab c", "a\xff \x00"} {
		show("Letters", func() any { return Letters(s) }, s)
		for _, n := range []int{-1, 0, 1, 3} {
			show("Total", func() any { return Total(s, n) }, s, n)
		}
		for _, skip := range []bool{false, true} {
			show("Later", func() any { return Later(s, skip) }, s, skip)
		}
		for _, i := range []int{-1, 0, 1} {
			for _, d := range []int{0, 1, 3} {
				show("Share", func() any { return Share(s, i, d) }, s, i, d)
			}
		}
	}
	for _, n := range []uint16{0, 1, 2, 9} {
		for _, d := range []uint16{0, 2, 5} {
			show("Halves", func() any { return Halves(n, d) }, n, d)
		}
	}
	names := []string{"", "1", "1 2", "2 a b", "1 23abc", "x"}
	for _, a := range names {
		for _, b := range names {
			show("Newer", func() any { return Newer(a, b) }, a, b)
		}
		for _, n := range []int{0, 1, 3, 5} {
			show("Most", func() any { return Most(a, n) }, a, n)
		}
	}
	for _, path := range []string{"", "/", "a", "a/", "a/b/c", "a//\xff"} {
		show("Folder", func() any { return Folder(path) }, path)
	}
	lists := [][]int{nil, {0}, {-1, 2}, {2, -1}, {2, -1, 2}}
	for _, a := range lists {
		for _, b := range lists {
			show("Same", func() any { return Same(a, b) }, a, b)
			show("Within", func() any { return Within(a, b) }, a, b)
			show("Mutual", func() any { return Mutual(a, b) }, a, b)
			show("Level", func() any { return Level(a, b) }, a, b)
		}
	}
}
