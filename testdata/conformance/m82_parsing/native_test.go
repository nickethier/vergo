package parsing

import (
	"encoding/json"
	"fmt"
	"strconv"
	"testing"
)

// An error is written as whether it is not nil.
type row struct {
	Name    string
	In, Out []string // Strings as "s" and hexadecimal bytes, others as written in Go.
	Panic   bool
}

// TestNativeParsing prints compiled Go observations for the differential test in
// internal/core.
func TestNativeParsing(t *testing.T) {
	words := func(values []any) (out []string) {
		for _, v := range values {
			switch v := v.(type) {
			case string:
				out = append(out, fmt.Sprintf("s%x", v))
			case nil, error:
				out = append(out, fmt.Sprint(v != nil))
			default:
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
		fmt.Printf("parsing/%d %s\n", strconv.IntSize, data)
	}
	list := func(values ...any) any { return values }
	numbers := []string{
		"", "0", "7", "42", "007", "+5", "-5", "+", "-", "--1", "_", "1_000", "12a", "a12", "0x1f", "ff", "FF", "g", " 1", "1 ", "\xff",
		"99", "100", "127", "128", "-128", "-129", "255", "256", "65535", "65536", "655350", "4294967295", "4294967296", "ffffffff", "100000000",
		"2147483647", "2147483648", "-2147483648", "-2147483649", "9223372036854775807", "9223372036854775808",
		"-9223372036854775808", "-9223372036854775809", "18446744073709551615", "18446744073709551616", "99999999999999999999999",
	}
	for _, s := range numbers {
		show("Port", func() any { return list(Port(s)) }, s)
		show("Number", func() any { return list(Number(s)) }, s)
		show("Wraps", func() any { return list(Wraps(s)) }, s)
		show("Setting", func() any { return list(Setting(s, 3)) }, s, 3)
		show("Signed", func() any { return list(Signed(s)) }, s)
		show("Small", func() any { return list(Small(s)) }, s)
		show("Hex", func() any { return list(Hex(s)) }, s)
		show("Quantity", func() any { return list(Quantity(s)) }, s)
		show("Digits", func() any { return list(Digits(s)) }, s)
	}
	for _, s := range []string{"", "1", "0", "t", "f", "T", "F", "true", "false", "True", "TRUE", "FALSE", "False", "tRUE", "yes", "11"} {
		show("Flag", func() any { return list(Flag(s)) }, s)
	}
	for _, s := range []string{"", "1", "1,2", "1,2,", ",", "3,-4,x", "x", "10,20,30"} {
		show("Total", func() any { return list(Total(s)) }, s)
	}
	for _, n := range []int{-1, 0, 50, 100, 101} {
		show("Percent", func() any { return list(Percent(n)) }, n)
		show("Typed", func() any { return Typed(n) }, n)
		for _, count := range []int{0, 7} {
			show("Average", func() any { return Average(n, count) }, n, count)
		}
	}
	for _, count := range []int{-1, 39, 40, 41} {
		for _, hour := range []int{8, 20, 21, 22, 23} {
			show("Admit", func() any { return list(Admit(count, hour)) }, count, hour)
			show("Wrapped", func() any { return Wrapped(count, hour) }, count, hour)
			for _, strict := range []bool{false, true} {
				show("Tolerate", func() any { return list(Tolerate(count, hour, strict)) }, count, hour, strict)
			}
		}
	}
}

// Go runs the methods of the rejected functions.
func TestNativeRejections(t *testing.T) {
	before := formatted
	if Counts(1) == nil || formatted != before+1 {
		t.Error("Counts did not call the Error method")
	}
	if Computed(0) || !Computed(2) {
		t.Error("Computed compared the wrong errors")
	}
	if n, err := Kept(1); n != 2 || err.(*RangeError).Value != 2 {
		t.Error("Kept did not change the error")
	}
}
