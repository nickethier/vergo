package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// The packages writes, rows and filters of internal/hunt/testdata compare the
// models of code that changes lists where they are with compiled Go. In these
// functions, a list has a second name or the code reads what it has overwritten.
// The model of the lists would give a wrong answer.
func TestPlaceRejections(t *testing.T) {
	const (
		stale  = "use of elements that an earlier append or store may have overwritten"
		shared = "append to a slice that something else may reach"
		lost   = "append to a slice in an element of a list, whose result does not go back into the list"
		read   = "store to a slice that something else may read"
		reach  = "store to a slice that something else may reach"
	)
	t.Setenv("GOWORK", "off")
	for dir, functions := range map[string]map[string]string{
		"../hunt/testdata/writes": {
			"BufFork": "two appends to one slice may write the same memory", "SplitAlias": read, "WriteTwo": reach,
			"WritePicked": "store to read-only slice", "RemoveTwice": stale,
		},
		"../hunt/testdata/rows": {
			"ForkElem": lost, "ForkStored": lost, "ForkVar": lost, "ForkFresh": lost, "Restore": lost, "CrossFields": lost, "CallAddvFork": lost, "TabPeekAdd": lost,
			"Shared": shared, "SharedOut": shared, "SwapRows": shared, "LoopKeep": shared, "TabLoopCopy": reach, "CopyList": read, "TabCopy": stale,
		},
		"../hunt/testdata/filters": {
			"F3": stale, "F11": stale, "F23": stale, "M23": stale, "M25": stale, "M28": stale, "F25": shared, "F28": shared, "M8": shared, "M10": shared, "M24": shared,
			"M7": lost, "M14": lost, "M5": read,
		},
		"../hunt/testdata/found": {
			"CopiedPointer": reach, "CopiedValue": reach, "CopiedBack": reach, "CopiedCounted": reach,
		},
	} {
		t.Run(dir[strings.LastIndex(dir, "/")+1:], func(t *testing.T) {
			t.Parallel()
			for name, want := range functions {
				if _, err := core.Load(dir, ".", name); err == nil || !strings.Contains(err.Error(), want) {
					t.Errorf("%s: want %q, got %v", name, want, err)
				}
			}
		})
	}
}

// A function that appends to lists in the elements of an argument may write to
// memory that the caller sees. Reports say so.
func TestElementAppendAssumption(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for name, want := range map[string][]string{
		"table.add": {"table.add.arg0.rows[]", "table.add.arg0.rows"}, "Grouped": nil, "Kept": {"Kept.arg0"}, "Masked": nil,
	} {
		got := map[string]bool{}
		for key := range core.ModelAssumptions([]*core.Program{evalLoad(t, "../../testdata/conformance/m124_places", ".", name)}) {
			if text, ok := strings.CutPrefix(key, "append.example.org/vergo/conformance/m124."); ok {
				got[text] = true
			}
		}
		wanted := map[string]bool{}
		for _, text := range want {
			wanted[text] = true
		}
		if !reflect.DeepEqual(got, wanted) {
			t.Errorf("%s: assumptions %v, want %v", name, got, wanted)
		}
	}
}

// Validate checks on the IR that no two slices in the elements of lists can
// share memory that an append writes to, see element_slices.go.
func TestElementSliceValidation(t *testing.T) {
	const row, lists = "record:row", "[]record:row"
	expr := func(op, typ string, args ...*core.Expr) *core.Expr { return &core.Expr{Op: op, Type: typ, Args: args} }
	number := func(n string) *core.Expr { return &core.Expr{Op: "const", Type: "int", Value: n} }
	get := func(l *core.Expr, i string) *core.Expr {
		return expr("field", "[]int", expr("read", row, l, number(i)))
	}
	put := func(l *core.Expr, i string, x *core.Expr) *core.Expr {
		return expr("put", lists, l, number(i), expr("struct", row, x))
	}
	push := func(s *core.Expr, n string) *core.Expr {
		return expr("append", "[]int", s, expr("list", "[]int", number(n)))
	}
	grow := func(l *core.Expr, i, n string) *core.Expr { return put(l, i, push(get(l, i), n)) }
	program := func(values ...*core.Expr) *core.Program {
		p := &core.Program{Version: 1, Package: "probe", Function: "f", Bits: 64, Records: map[string]core.Record{row: {Name: "row", Fields: []core.Field{{Name: "vals", Type: "[]int"}}}}, Inputs: []string{lists, "[]int"}, Entry: &core.Node{Kind: "return", Values: values}}
		seen := map[*core.Expr]bool{}
		var visit func(*core.Expr)
		visit = func(e *core.Expr) {
			for _, a := range e.Args {
				visit(a)
			}
			if !seen[e] && (e.Op == "make" || e.Op == "append" || e.Op == "put" || e.Op == "read" || e.Op == "substring") {
				seen[e] = true
				p.Entry.Checks = append(p.Entry.Checks, e)
			}
		}
		for _, v := range values {
			visit(v)
			p.Results = append(p.Results, v.Type)
		}
		return p
	}
	const shared, lost = "append to a slice that something else may reach", "whose result does not go back into the list"
	argument, slice := &core.Expr{Op: "arg", Type: lists}, &core.Expr{Op: "arg", Type: "[]int", ID: 1}
	spare := expr("make", "[]int", number("1"), number("4"))
	full := expr("make", "[]int", number("2"), number("2"))
	fresh := expr("list", lists, expr("struct", row, full), expr("struct", row, full))
	grown := grow(fresh, "0", "1")
	for name, tc := range map[string]struct {
		p    *core.Program
		want string
	}{
		"append":                 {program(grown), ""},
		"append twice":           {program(grow(grown, "0", "2")), ""},
		"append to both":         {program(grow(grown, "1", "2")), ""},
		"append to argument":     {program(push(get(argument, "0"), "1")), ""},
		"append after read":      {program(get(grown, "0"), grow(grown, "0", "2")), ""},
		"append without storing": {program(push(get(grown, "0"), "2"), grown), ""},
		"new arrays":             {program(push(get(fresh, "0"), "1"), push(get(fresh, "0"), "2")), ""},
		"spare capacity":         {program(grow(expr("list", lists, expr("struct", row, spare)), "0", "1")), shared},
		"input as element":       {program(grow(expr("list", lists, expr("struct", row, slice)), "0", "1")), shared},
		"copied element":         {program(grow(put(grown, "1", get(grown, "0")), "0", "1")), shared},
		"list twice":             {program(push(get(expr("append", lists, argument, argument), "0"), "1")), shared},
		"stored elsewhere":       {program(grow(put(grown, "1", push(get(grown, "0"), "1")), "0", "2")), shared},
		"result twice":           {program(push(get(grown, "0"), "2"), push(get(grown, "0"), "3")), lost},
		"result and element":     {program(push(get(grown, "0"), "2"), grow(grown, "0", "3")), lost},
		"argument twice":         {program(push(get(argument, "0"), "1"), push(get(argument, "0"), "2")), lost},
	} {
		if err := core.Validate(tc.p); tc.want == "" && err != nil || tc.want != "" && (err == nil || !strings.Contains(err.Error(), tc.want)) {
			t.Errorf("%s: %v, want %q", name, err, tc.want)
		}
	}
}
