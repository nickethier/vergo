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
		"Counted": built.Counted, "Doubled": built.Doubled, "Swapped": built.Swapped, "Reversed": built.Reversed, "SplitN": built.SplitN,
		"Tail": built.Tail, "Suffix": built.Suffix, "Marked": built.Marked, "Filled": built.Filled, "Grown": built.Grown,
		"Numbered": built.Numbered, "Paired": built.Paired, "Pointed": built.Pointed,
	}
	compareFunctions(t, "./testdata/built", functions, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[int]():
			return []int{-1, 0, 2, 4}
		case reflect.TypeFor[uint8]():
			return []uint8{',', 0xff}
		case reflect.TypeFor[string]():
			return []string{"", ",", "a,,b\xff", "ab"}
		case reflect.TypeFor[[]string]():
			return [][]string{nil, {"a", "", "b"}}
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
		"Behind": "something else may reach", "Shared": "something else may reach",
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

// A store must not show through a second name for the same memory, and a part
// must not reach the spare capacity.
func TestSliceWriteBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]string{
		"Prefix":  "may have overwritten",
		"Overlap": "something else may read", "Copied": "something else may read", "Both": "something else may read",
		"Either": "something else may read", "Hidden": "something else may read",
	} {
		if _, err := core.Load("../../testdata/conformance/m75_writes", ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: %v, want %q", name, err, want)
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
			if !seen[e] && (e.Op == "make" || e.Op == "append" || e.Op == "put" || e.Op == "substring") {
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
	full, literal := list("make", constant("2"), constant("2")), list("list", constant("5"))
	set := func(base *core.Expr, n string) *core.Expr { return list("put", base, constant("0"), constant(n)) }
	part := func(base, lo, hi *core.Expr) *core.Expr { return list("substring", base, lo, hi) }
	length := func(e *core.Expr) *core.Expr { return &core.Expr{Op: "len", Type: "int", Args: []*core.Expr{e}} }
	longer := put(a, "1")
	unused := program(longer)
	unused.Entry.Checks = append(unused.Entry.Checks, put(a, "2"))
	unusedPart := program(constant("0"))
	unusedPart.Results = []string{"int"}
	unusedPart.Entry.Values = []*core.Expr{length(part(arg, constant("0"), constant("1")))}
	unusedPart.Entry.Checks = unusedPart.Entry.Values[0].Args[:1]
	unchecked := program(longer)
	unchecked.Entry.Checks = nil
	// Rechecking the same graph must see changed ownership in a helper,
	// even when the call site and the helper's signature are unchanged.
	helper := program(put(arg, "1"))
	caller := program(list("call", arg))
	caller.Function = "caller"
	caller.Callees = []*core.Program{helper}
	caller.Entry.Checks = caller.Entry.Values
	if err := core.Validate(caller); err != nil {
		t.Fatal(err)
	}
	helper.Entry.Checks = append(helper.Entry.Checks, put(arg, "2"))
	if err := core.Validate(caller); err == nil || !strings.Contains(err.Error(), "two appends") {
		t.Fatalf("changed helper: %v", err)
	}

	for name, tc := range map[string]struct {
		p    *core.Program
		want string
	}{
		"one append":         {program(longer), ""},
		"base and next":      {program(a, longer), ""},
		"argument":           {program(arg), ""},
		"two literals":       {program(put(list("list", constant("0")), "1"), put(list("list", constant("0")), "2")), ""},
		"store":              {program(set(a, "1")), ""},
		"store twice":        {program(set(set(a, "1"), "2")), ""},
		"part":               {program(part(arg, constant("1"), length(arg))), ""},
		"part of full":       {program(part(arg, constant("0"), constant("1"))), ""},
		"unused part":        {unusedPart, ""},
		"part of made":       {program(part(list("make", constant("2"), constant("2")), constant("0"), constant("1"))), ""},
		"part of stored":     {program(part(set(full, "1"), constant("0"), constant("1"))), ""},
		"part with capacity": {program(part(a, constant("0"), constant("1"))), ""},
		"store to argument":  {program(set(arg, "1")), "something else may reach"},
		"stale value":        {program(a, set(a, "1")), "may have overwritten"},
		"stale append":       {program(longer, set(a, "1")), "two appends"},
		"stale part":         {program(part(full, constant("0"), length(full)), set(full, "1")), "may have overwritten"},
		"stale literal":      {program(literal, set(literal, "1")), "may have overwritten"},
		"two stores":         {program(set(a, "1"), set(a, "2")), "may have overwritten"},
		"store to part":      {program(set(part(full, constant("0"), length(full)), "1")), ""},
		"append to part":     {program(put(part(full, constant("0"), length(full)), "1")), ""},
		"wrong store":        {program(list("put", a, constant("0"), &core.Expr{Op: "const", Type: "bool", Value: "true"})), "expected int"},
		"two appends":        {program(longer, put(a, "2")), "two appends"},
		"chain and base":     {program(put(longer, "2"), put(a, "3")), "two appends"},
		"unused append":      {unused, "two appends"},
		"append to argument": {program(put(arg, "1")), ""},
		"two to argument":    {program(put(arg, "1"), put(arg, "2")), "two appends"},
		"store after append": {program(set(put(arg, "1"), "2")), "something else may reach"},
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
