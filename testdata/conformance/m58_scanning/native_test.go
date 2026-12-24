package scanning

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

// TestNativeScanning prints compiled Go observations for the differential test
// in internal/core.
func TestNativeScanning(t *testing.T) {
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
		fmt.Printf("scanning/%d %s\n", strconv.IntSize, data)
	}
	texts := []string{"", " ", "  a ", "a", ",", ",a", "ab,c,", "\xff,\x00", "0", "12x", "1234", "12345", "x1", "aab", "ba", "é é"}
	for _, s := range texts {
		show("Trim", func() []any { return []any{Trim(s)} }, s)
		show("Cut", func() []any { a, b := Cut(s); return []any{a, b} }, s)
		show("Digits", func() []any { a, b, ok := Digits(s); return []any{a, b, ok} }, s)
		show("Double", func() []any { return []any{Double(s)} }, s)
		for _, sep := range []byte{',', ' ', 0xff} {
			show("Last", func() []any { return []any{Last(s, sep)} }, s, sep)
		}
		for _, n := range []int{-1, 1, 2, 3, 100} {
			show("Chunks", func() []any { return []any{Chunks(s, n)} }, s, n)
			show("Ascending", func() []any { return []any{Ascending(s, n)} }, s, n)
		}
		for _, u := range []string{"", "a", "ab,d", s} {
			show("Shared", func() []any { return []any{Shared(s, u)} }, s, u)
		}
	}
}
