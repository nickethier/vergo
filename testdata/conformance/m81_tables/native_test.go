package tables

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

// TestNativeTables prints compiled Go observations for the differential test in
// internal/core.
func TestNativeTables(t *testing.T) {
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
		fmt.Printf("tables/%d %s\n", strconv.IntSize, data)
	}
	list := func(values ...any) any { return values }
	for _, r := range []rune{-1, 0, 8, 9, 13, 14, ' ', 'a', 0x84, 0x85, 0xa0, 0xa1, 0x1680, 0x1fff, 0x2000, 0x200a, 0x200b, 0x2028, 0x202f, 0x205f, 0x3000, 0x3001, 0xd800, 0x12000, 0x10ffff, 0x7fffffff} {
		show("Space", func() any { return Space(r) }, r)
	}
	for _, s := range []string{"", " ", "a", " a b ", "\t\n", "\u00a0a\u3000", "\u2003", "\xff ", " \xc2", "\xa0x", "é \x00"} {
		show("Clean", func() any { return Clean(s) }, s)
		show("Blank", func() any { return Blank(s) }, s)
	}
	for _, s := range []string{"", "a", "a=b", " a = b c # d", "#a=b", "=b", " \t=", "a=b=c"} {
		show("Setting", func() any {
			name, value, ok := Setting(s)
			return list(name, value, ok)
		}, s)
	}
	for _, weight := range []int{-1, 0, 1, 2, 5, 6, 10, 11, 20, 30, 31, 101} {
		show("Parcel", func() any { return list(Parcel(weight)) }, weight)
		show("Position", func() any { return Position(weight) }, weight)
		show("Label", func() any { return Label(weight) }, weight)
		for _, letter := range []bool{false, true} {
			show("Either", func() any { return list(Either(weight, letter)) }, weight, letter)
		}
	}
	texts := []string{"", "a", "A", "ab", "Straße", "STRASSE", "é", "É", "ǅ", "ǆ", "\u212a", "k", "\xff", "\ufffd", "aé", "AÉ"}
	for i, a := range texts {
		for _, b := range []string{a, texts[(i+1)%len(texts)], texts[(i+3)%len(texts)]} {
			show("Same", func() any { return Same(a, b) }, a, b)
		}
	}
	for _, i := range []uint8{0, 3, 63, 64, 65, 66, 199, 200, 255} {
		show("Step", func() any { return Step(i) }, i)
	}
	for _, r := range []rune{-1, 'A', 'z', 0xc9, 0x100, 0x101, 0x130, 0x1c4, 0x1c5, 0x10a0, 0x2160, 0x1e921, 0x10ffff} {
		show("Lower", func() any { return Lower(r) }, r)
		show("Upper", func() any { return Upper(r) }, r)
	}
	for _, name := range []string{"", "free", "team", "firm", "firms"} {
		for _, yearly := range []bool{false, true} {
			show("Limit", func() any { return Limit(name, yearly) }, name, yearly)
		}
		show("Unchecked", func() any { return Unchecked(name) }, name)
		show("Costly", func() any { return Costly(name) }, name)
	}
	for _, name := range []string{"", "eu", "us", "asia", "as"} {
		show("Region", func() any { return Region(name) }, name)
	}
}
