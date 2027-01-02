package core_test

import (
	"errors"
	"fmt"
	"math"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/hunt/testdata/parsefloat"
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

const parseFixture = "../hunt/testdata/parsefloat"

func TestParseFloatAnswers(t *testing.T) {
	t.Setenv("GOWORK", "off")
	p := evalLoad(t, parseFixture, ".", "Read")
	check := func(input string, bits uint64, failed bool, want uint64) {
		t.Helper()
		var flag uint64
		if failed {
			flag = 1
		}
		got, err := core.EvalAnswers(p, []core.Value{stringValue(input)}, 1, func(a core.Answer) core.Value {
			if a.Call != "strconv.ParseFloat" {
				t.Fatalf("unexpected call %+v", a)
			}
			if a.Part == 0 {
				return core.Value{Word: bits}
			}
			return core.Value{Word: flag}
		})
		if err != nil || len(got) != 2 || got[0].Word != want || got[1].Word != flag {
			t.Errorf("%q (%#x, %v): %v, %v, want %#x, %d", input, bits, failed, got, err, want, flag)
		}
	}
	for _, tc := range floatParses {
		x, e := strconv.ParseFloat(tc.input, 64)
		check(tc.input, math.Float64bits(x), e != nil, tc.bits)
		// No relation to the text, even for an invalid input.
		check("!", tc.bits, false, tc.bits)
		want := uint64(0)
		if math.IsInf(x, 0) {
			want = tc.bits
		}
		check("1", tc.bits, true, want)
	}
}

func TestParseFloatBoundary(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for _, name := range []string{"Dynamic", "OtherWidth", "Detail", "ErrorText", "EqualErrors", "RangeError"} {
		if _, err := core.Load(parseFixture, ".", name); err == nil || strings.Contains(err.Error(), "crashed") {
			t.Errorf("%s: expected refusal, got %v", name, err)
		} else if (name == "Dynamic" || name == "OtherWidth") && !strings.Contains(err.Error(), "constant bitSize of 64") {
			t.Errorf("%s: %v", name, err)
		}
	}
	for _, name := range []string{"Read", "Discard", "ErrorOnly", "Two"} {
		p := evalLoad(t, parseFixture, ".", name)
		roots := []*core.Program{p}
		claims := core.ModelAssumptions(roots)
		if claims[core.ParseFloatKey] != core.ParseFloatAssumption || claims[core.UnknownCallsKey] != "" {
			t.Errorf("%s: %v", name, claims)
		}
		if err := core.OnlyForRules(roots); err == nil || !strings.Contains(err.Error(), "strconv.ParseFloat") {
			t.Errorf("%s: contract: %v", name, err)
		}
		_, shape, err := core.RenderWithInterface(p, "auto")
		if err != nil {
			t.Fatal(err)
		}
		rendered := []core.RenderInterface{shape}
		if err := core.CheckBoundaryAssumptions(rendered, claims); err != nil {
			t.Fatal(err)
		}
		delete(claims, core.ParseFloatKey)
		if err := core.CheckBoundaryAssumptions(rendered, claims); err == nil {
			t.Errorf("%s: accepted missing assumption", name)
		}
	}
}

// A fresh world key selects each result, even for the same input text.
// Feed Go's results into the evaluator and compare the caller's observations.
func TestParseFloatCallers(t *testing.T) {
	t.Setenv("GOWORK", "off")
	check := func(p *core.Program, args []core.Value, calls []string, want bool) {
		t.Helper()
		keys := map[string]int{}
		got, err := core.EvalAnswers(p, args, 100, func(a core.Answer) core.Value {
			k := fmt.Sprint(a.Key)
			i, ok := keys[k]
			if !ok {
				i = len(keys)
				keys[k] = i
			}
			if i >= len(calls) {
				t.Fatalf("%s: unexpected call %+v", p.Function, a)
			}
			x, err := strconv.ParseFloat(calls[i], 64)
			if a.Part == 0 {
				return core.Value{Word: math.Float64bits(x)}
			}
			if err != nil {
				return core.Value{Word: 1}
			}
			return core.Value{}
		})
		if err != nil || len(got) != 1 || (got[0].Word != 0) != want {
			t.Fatalf("%s(%q): %v %v, want %v", p.Function, calls, got, err, want)
		}
	}
	for name, native := range map[string]func(string) bool{
		"Negative": parsefloat.Negative, "Infinite": parsefloat.Infinite, "Missing": parsefloat.Missing,
		"Fraction": parsefloat.Fraction, "Finite": parsefloat.Finite, "Method": parsefloat.Method,
		"Through": parsefloat.Through, "Failed": parsefloat.Failed, "Two": parsefloat.Two,
	} {
		p := evalLoad(t, parseFixture, ".", name)
		for _, tc := range floatParses {
			s := tc.input
			check(p, []core.Value{stringValue(s)}, []string{s, s}, native(s))
		}
		if name == "Two" {
			check(p, []core.Value{stringValue("1")}, []string{"1", "2"}, false)
		}
	}
	for name, native := range map[string]func(string, string) bool{
		"Choose": parsefloat.Choose, "Copy": parsefloat.Copy, "Partial": parsefloat.Partial,
		"Capture": parsefloat.Capture, "Change": parsefloat.Change, "Reassign": parsefloat.Reassign,
	} {
		p := evalLoad(t, parseFixture, ".", name)
		for _, a := range []string{"-1", "NaN", "1e309", "bad"} {
			for _, b := range []string{"-2", "0", "Inf", "bad"} {
				check(p, []core.Value{stringValue(a), stringValue(b)}, []string{a, b}, native(a, b))
			}
		}
	}
}

// Even though the result is independent of the string, Go evaluates
// the argument before the call. A panic there cannot be discarded.
func TestParseFloatArgument(t *testing.T) {
	t.Setenv("GOWORK", "off")
	p := evalLoad(t, parseFixture, ".", "First")
	_, err := core.EvalAnswers(p, []core.Value{stringValue("")}, 1, func(core.Answer) core.Value {
		t.Fatal("called ParseFloat after a bounds failure")
		return core.Value{}
	})
	if !errors.Is(err, core.ErrInvalid) && !errors.Is(err, core.ErrPanic) {
		t.Fatalf("expected bounds failure, got %v", err)
	}
}
