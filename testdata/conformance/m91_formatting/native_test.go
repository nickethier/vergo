package formatting

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"strings"
	"testing"
)

type row struct {
	Name    string
	In, Out []string // Strings as "s" and hexadecimal bytes, others as written in Go.
	Panic   bool
}

// TestNativeFormatting prints compiled Go observations for the differential
// test in internal/core.
func TestNativeFormatting(t *testing.T) {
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
	show := func(name string, call func() any, in ...any) {
		r := row{Name: name, In: words(in)}
		func() {
			defer func() { r.Panic = recover() != nil }()
			r.Out = words([]any{call()})
		}()
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("formatting/%d %s\n", strconv.IntSize, data)
	}
	// Go writes two digits at a time, nine at a time on 32 bits, and has a table
	// for the numbers below 100.
	numbers := []int64{
		0, 1, 9, 10, 11, 99, 100, 101, 109, 999, 1000, 9999, 10000, 123456, 1234567, 99999999, 100000000,
		999999999, 1000000000, 1<<31 - 1, 1 << 31, 1 << 32, 99999999999, 1000000000000000000, math.MaxInt64,
	}
	for _, n := range numbers {
		for _, n := range []int64{n, -n} {
			show("Decimal", func() any { return Decimal(n) }, n)
			show("Hex", func() any { return Hex(n) }, n)
			show("Appended", func() any { return Appended([]byte("a-"), n) }, "a-", n)
			show("Itoa", func() any { return Itoa(int(n)) }, int(n))
			if n >= 0 {
				show("Base36", func() any { return Base36(uint64(n)) }, n)
			}
			if n == int64(uint16(n)) {
				show("Binary", func() any { return Binary(uint16(n)) }, n)
			}
			if n == int64(uint8(n)) {
				show("Version", func() any { return Version(uint8(n)) }, n)
				show("Padded", func() any { return Padded(uint8(n)) }, n)
				show("Framed", func() any { return Framed(uint8(n)) }, n)
			}
		}
	}
	for _, n := range []int64{math.MinInt64, math.MinInt32} {
		show("Decimal", func() any { return Decimal(n) }, n)
		show("Hex", func() any { return Hex(n) }, n)
	}
	show("Itoa", func() any { return Itoa(math.MinInt) }, math.MinInt)
	for _, ns := range [][]int8{{}, {0}, {-128, 127}, {5, -5, 42, -99}} {
		show("Listed", func() any { return Listed(ns) }, ns)
	}
	texts := []string{
		"", "1", "12px", "px", "2024-01", "0", "a1", "/", "//", "a/", "a//", "/a/b//", "é.", "é\xa9.", "\xff!", "wait...!?", " . ", "?",
		`"a"`, `"`, `'"'`, `it's`, `'it's"`, "\x00", "\x801\xff", "9é9",
	}
	for _, s := range texts {
		show("Unit", func() any { return Unit(s) }, s)
		show("Folder", func() any { return Folder(s) }, s)
		show("Sentence", func() any { return Sentence(s) }, s)
		show("Unquoted", func() any { return Unquoted(s) }, s)
		show("Region", func() any { return Region(s) }, s)
	}
	for _, n := range []int{-3, -2, -1, 0, 1, 2, 3, 4, 99, 100, 101, math.MaxInt, math.MinInt} {
		show("Limit", func() any { return Limit(n) }, n)
		show("Half", func() any { return Half(n) }, n)
		show("Code", func() any { return Code(n) }, n)
		show("Check", func() any { return Check(n) }, n)
		for _, d := range []int{0, 2, -1} {
			show("Quotient", func() any { return Quotient(n, d) }, n, d)
		}
	}
	for i := -1; i <= 3; i++ {
		for j := -1; j <= 4; j++ {
			show("Beyond", func() any { return Beyond(i, j) }, i, j)
		}
	}
}

// Every byte is in or outside a set as Go says.
func TestSets(t *testing.T) {
	for b := range 256 {
		s := string([]byte{byte(b)})
		if got, want := Unit(s) == "", b >= '0' && b <= '9'; got != want {
			t.Errorf("Unit(%q) removes it: %t", s, got)
		}
		if got, want := Sentence(s) == "", strings.Contains(".!? ", s); got != want {
			t.Errorf("Sentence(%q) removes it: %t", s, got)
		}
	}
}
