package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/built"
)

const builtFixture = "../../testdata/conformance/m63_built"

// Compare compiled Go, the evaluator and both Lean definitions for functions
// that make slices.
func TestBuiltSlices(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	functions := map[string]any{
		"Evens": built.Evens, "EvenWords": built.EvenWords, "Names": built.Names, "Keep": built.Keep, "Halves": built.Halves,
		"Split": built.Split, "Longest": built.Longest, "Older": built.Older, "Sized": built.Sized, "Fixed": built.Fixed,
		"Pair": built.Pair, "Nothing": built.Nothing, "Items": built.Items, "Join": built.Join, "Bytes": built.Bytes,
		"Spelled": built.Spelled, "Same": built.Same, "Last": built.Last, "Added": built.Added,
	}
	compareFunctions(t, "./testdata/built", functions, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[int]():
			return []int{-1, 0, 2, 4}
		case reflect.TypeFor[uint8]():
			return []uint8{',', 0xff}
		case reflect.TypeFor[string]():
			return []string{"", ",", "a,,b\xff", "ab"}
		case reflect.TypeFor[[]int]():
			return [][]int{nil, {}, {3}, {-2, 5, 4, 4}}
		case reflect.TypeFor[[]uint64]():
			return [][]uint64{nil, {1 << 63, 1, 6}}
		case reflect.TypeFor[[]byte]():
			return [][]byte{nil, {0, 255}}
		}
		return [][]built.Item{nil, {{}}, {{Name: "a", N: -3, Tags: []int{7}}, {Name: "b\xff", N: 2}, {N: 1 << 30, Tags: []int{8, 9}}}}
	})
}

// Each of these functions gives a result that a list cannot describe, or
// writes memory that something else can reach.
func TestBuiltSliceBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]string{
		"Two": "two appends to one slice", "Unused": "two appends to one slice",
		"Behind": "something else may reach", "Grow": "something else may reach", "Through": "something else may reach", "Shared": "something else may reach",
		"Reuse": "slice xs", "Store": "read-only slice", "Missing": "comparison of a slice with nil",
	} {
		if _, err := core.Load(builtFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: %v, want %q", name, err, want)
		}
	}
	for _, name := range []string{"Evens", "Same"} {
		p := evalLoad(t, builtFixture, ".", name)
		if core.ModelAssumptions([]*core.Program{p})[core.BuiltSlicesAssumptionKey] == "" {
			t.Errorf("%s: missing assumption", name)
		}
	}
}

// Validation repeats the memory rules, so forged IR cannot avoid them.
func TestBuiltSliceTampering(t *testing.T) {
	constant := func(n string) *core.Expr { return &core.Expr{Op: "const", Type: "int", Value: n} }
	list := func(op string, args ...*core.Expr) *core.Expr {
		return &core.Expr{Op: op, Type: "[]int", Args: args}
	}
	fresh := func() *core.Expr { return list("make", constant("1"), constant("4")) }
	put := func(base *core.Expr, n string) *core.Expr { return list("append", base, list("list", constant(n))) }
	program := func(values ...*core.Expr) *core.Program {
		p := &core.Program{Version: 1, Package: "probe", Function: "f", Bits: 64, Inputs: []string{"[]int"}, Entry: &core.Node{Kind: "return", Values: values}}
		for range values {
			p.Results = append(p.Results, "[]int")
		}
		// Every operation that can fail or write is a check, in evaluation order.
		seen := map[*core.Expr]bool{}
		var visit func(*core.Expr)
		visit = func(e *core.Expr) {
			for _, a := range e.Args {
				visit(a)
			}
			if !seen[e] && (e.Op == "make" || e.Op == "append") {
				seen[e] = true
				p.Entry.Checks = append(p.Entry.Checks, e)
			}
		}
		for _, v := range values {
			visit(v)
		}
		return p
	}
	arg := &core.Expr{Op: "arg", Type: "[]int"}
	a := fresh()
	longer := put(a, "1")
	unused := program(longer)
	unused.Entry.Checks = append(unused.Entry.Checks, put(a, "2"))
	unchecked := program(longer)
	unchecked.Entry.Checks = nil
	for name, tc := range map[string]struct {
		p    *core.Program
		want string
	}{
		"one append":         {program(longer), ""},
		"base and next":      {program(a, longer), ""},
		"argument":           {program(arg), ""},
		"two literals":       {program(put(list("list", constant("0")), "1"), put(list("list", constant("0")), "2")), ""},
		"two appends":        {program(longer, put(a, "2")), "two appends"},
		"chain and base":     {program(put(longer, "2"), put(a, "3")), "two appends"},
		"unused append":      {unused, "two appends"},
		"append to argument": {program(put(arg, "1")), "something else may reach"},
		"missing check":      {unchecked, "check"},
		"one size":           {program(list("make", constant("1"))), "operand"},
		"empty literal":      {program(list("list")), "literal"},
		"wrong element":      {program(list("list", &core.Expr{Op: "const", Type: "bool", Value: "true"})), "expected int"},
	} {
		err := core.Validate(tc.p)
		if tc.want == "" && err != nil || tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)) {
			t.Errorf("%s: %v, want %q", name, err, tc.want)
		}
	}
}
