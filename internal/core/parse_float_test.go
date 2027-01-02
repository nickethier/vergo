package core_test

import (
	"errors"
	"math"
	"strconv"
	"testing"
)

// The input and error class matter even when the number is identical.
// In particular a trailing byte turns an overflow into a syntax error.
var floatParses = []struct {
	input string
	bits  uint64
	err   error
}{
	{"0", 0, nil},
	{"-0", 1 << 63, nil},
	{"-1e-9999", 1 << 63, nil},
	{"0.1", 0x3fb999999999999a, nil},
	{"1_2.5e-1", 0x3ff4000000000000, nil},
	{"0x1.8p+1", 0x4008000000000000, nil},
	{"9007199254740993", 0x4340000000000000, nil},
	{"9007199254740995", 0x4340000000000002, nil},
	{"0x1.00000000000008p0", 0x3ff0000000000000, nil},
	{"0x1.00000000000018p0", 0x3ff0000000000002, nil},
	{"0x1p-1075", 0, nil},
	{"0x1p-1074", 1, nil},
	{"5e-324", 1, nil},
	{"0x1.fffffffffffffp+1023", 0x7fefffffffffffff, nil},
	{"0x1p1024", 0x7ff0000000000000, strconv.ErrRange},
	{"1e309", 0x7ff0000000000000, strconv.ErrRange},
	{"-1e309", 0xfff0000000000000, strconv.ErrRange},
	{"+Inf", 0x7ff0000000000000, nil},
	{"-Infinity", 0xfff0000000000000, nil},
	{"nAn", math.Float64bits(math.NaN()), nil},
	{"+NaN", 0, strconv.ErrSyntax},
	{"", 0, strconv.ErrSyntax},
	{"0x1", 0, strconv.ErrSyntax},
	{"1e309x", 0, strconv.ErrSyntax},
	{"1__2", 0, strconv.ErrSyntax},
	{" 1", 0, strconv.ErrSyntax},
	{"1\x00", 0, strconv.ErrSyntax},
	{"\xff", 0, strconv.ErrSyntax},
}

func TestParseFloatGo(t *testing.T) {
	for _, tc := range floatParses {
		x, err := strconv.ParseFloat(tc.input, 64)
		if math.Float64bits(x) != tc.bits || !errors.Is(err, tc.err) {
			t.Errorf("ParseFloat(%q, 64) = %#x, %v, want %#x, %v", tc.input, math.Float64bits(x), err, tc.bits, tc.err)
		}
		if err != nil {
			e, ok := err.(*strconv.NumError)
			if !ok || e.Func != "ParseFloat" || e.Num != tc.input || e.Err != tc.err {
				t.Errorf("ParseFloat(%q, 64) error = %#v", tc.input, err)
			}
		}
	}
}
