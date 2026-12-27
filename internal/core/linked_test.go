package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/linked"
)

// Compare compiled Go, the evaluator and both Lean definitions for functions on
// lists and trees.
func TestLinkedOracle(t *testing.T) {
	compareLinked(t, map[string]any{
		"Node.Len": (*linked.Node).Len, "Node.Sum": (*linked.Node).Sum, "Find": linked.Find, "Push": linked.Push, "Append": linked.Append,
		"Reverse": linked.Reverse, "Of": linked.Of, "Two": linked.Two, "Second": linked.Second, "Last": linked.Last, "Split": linked.Split,
		"Tail": linked.Tail, "Lens": linked.Lens, "Queue.With": linked.Queue.With, "Queue.Len": (*linked.Queue).Len,
		"Tree.Size": (*linked.Tree).Size, "Tree.Depth": (*linked.Tree).Depth, "Tree.Mirror": (*linked.Tree).Mirror, "Tree.Path": (*linked.Tree).Path,
		"Tree.Spot": (*linked.Tree).Spot, "Ring.Total": (*linked.Ring).Total, "Words": linked.Words,
	})
}

// The same for functions that call themselves on other values.
func TestRecursionOracle(t *testing.T) {
	compareLinked(t, map[string]any{
		"Fact": linked.Fact, "Fib": linked.Fib, "GCD": linked.GCD, "DivMod": linked.DivMod, "Total": linked.Total, "Down": linked.Down,
		"Digits": linked.Digits, "Facts": linked.Facts, "Nested": linked.Nested,
	})
}

func compareLinked(t *testing.T, functions map[string]any) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	three := linked.Of([]int{3, -1, 2})
	leaf := &linked.Tree{Name: "b", At: linked.Point{X: -5, Y: 9}, Open: true}
	tree := &linked.Tree{Name: "c", Left: &linked.Tree{Name: "a", Right: leaf}, Right: leaf}
	compareFunctions(t, "./testdata/linked", functions, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[*linked.Node]():
			return []*linked.Node{nil, {Val: 4}, three}
		case reflect.TypeFor[linked.Node]():
			return []linked.Node{{}, *three}
		case reflect.TypeFor[[]*linked.Node]():
			return [][]*linked.Node{nil, {three, nil, three.Next}}
		case reflect.TypeFor[linked.Queue]():
			return []linked.Queue{{}, {Head: three, Name: "q"}}
		case reflect.TypeFor[*linked.Queue]():
			return []*linked.Queue{nil, {}, {Head: three, Name: "q"}}
		case reflect.TypeFor[*linked.Tree]():
			return []*linked.Tree{nil, leaf, tree}
		case reflect.TypeFor[*linked.Ring]():
			ring := &linked.Ring{Notes: []string{"a"}, N: 200}
			return []*linked.Ring{nil, ring, {Out: ring, Ins: &linked.Ring{Ins: ring, N: 3}, N: 1}}
		case reflect.TypeFor[*linked.Item[string]]():
			return []*linked.Item[string]{nil, {Val: "a", Next: &linked.Item[string]{}}}
		case reflect.TypeFor[string]():
			return []string{"", "a", "b", "d"}
		case reflect.TypeFor[bool]():
			return []bool{false, true}
		case reflect.TypeFor[[]int]():
			return [][]int{nil, {5}, {1, -2, 4}}
		case reflect.TypeFor[uint8]():
			return []uint8{0, 1, 7, 45}
		}
		return []int{-1, 0, 1, 2, 5}
	})
}

// Only code with lists or recursion has these assumptions.
func TestLinkedAssumptions(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for name, want := range map[string][2]bool{
		"Node.Len": {true, false}, "Tree.Size": {true, true}, "Push": {true, false}, "Queue.Len": {true, false}, "Lens": {true, false},
		"Fact": {false, true}, "Facts": {false, true},
	} {
		p := evalLoad(t, "./testdata/linked", ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			all := core.ModelAssumptions([]*core.Program{p})
			if got := [2]bool{all[core.LinkedValuesAssumptionKey] != "", all[core.RecursionAssumptionKey] != ""}; got != want {
				t.Errorf("%s: got %v", name, got)
			}
		}
	}
	p := evalLoad(t, "./testdata/linked", ".", "Ring.Total")
	if text := core.ModelAssumptions([]*core.Program{p})["skipped_fields.github.com/nickethier/vergo/internal/core/testdata/linked.Ring"]; !strings.Contains(text, "Notes ([]string)") {
		t.Errorf("no word about the field that has no model: %q", text)
	}
}

// Validate checks what a node can hold, and Execute what a list can be.
func TestLinkedValidation(t *testing.T) {
	t.Setenv("GOWORK", "off")
	const node = "record:github.com/nickethier/vergo/internal/core/testdata/linked.Node"
	const pointer = "record:*github.com/nickethier/vergo/internal/core/testdata/linked.Node"
	for name, change := range map[string]func(p *core.Program, r, s *core.Record){
		"fields of the pointer": func(p *core.Program, r, s *core.Record) { r.Fields = []core.Field{{Name: "NonNil", Type: "bool"}} },
		"skipped":               func(p *core.Program, r, s *core.Record) { r.Skipped = []core.SkippedField{{Name: "A", Type: "int"}} },
		"not a pointer":         func(p *core.Program, r, s *core.Record) { r.Pointer = false },
		"linked node":           func(p *core.Program, r, s *core.Record) { s.Linked = true },
		"no way back":           func(p *core.Program, r, s *core.Record) { s.Fields[1].Type = "int" },
		"slice":                 func(p *core.Program, r, s *core.Record) { s.Fields[0].Type = "[]uint8" },
		"map":                   func(p *core.Program, r, s *core.Record) { s.Fields[0].Type = "map[uint8]bool" },
		"itself":                func(p *core.Program, r, s *core.Record) { s.Fields[0].Type = node },
		"unknown":               func(p *core.Program, r, s *core.Record) { s.Fields[0].Type = "record:other" },
	} {
		p := evalLoad(t, "./testdata/linked", ".", "Push")
		r, s := p.Records[pointer], p.Records[node]
		if !r.Linked || !r.Pointer || core.Validate(p) != nil {
			t.Fatal("no valid list")
		}
		s.Fields = append([]core.Field(nil), s.Fields...)
		change(p, &r, &s)
		p.Records[pointer], p.Records[node] = r, s
		if core.Validate(p) == nil {
			t.Errorf("%s: accepted", name)
		}
	}
	for name, change := range map[string]func(e *core.Expr){
		"flag":      func(e *core.Expr) { e.Args[0].Value = "false" },
		"no flag":   func(e *core.Expr) { e.Args = e.Args[1:] },
		"open flag": func(e *core.Expr) { e.Args[0] = &core.Expr{Op: "!", Type: "bool", Args: []*core.Expr{e.Args[0]}} },
		"nil":       func(e *core.Expr) { *e = core.Expr{Op: "const", Type: pointer, Value: "0"} },
	} {
		p := evalLoad(t, "./testdata/linked", ".", "Push")
		change(p.Entry.Values[0])
		if core.Validate(p) == nil {
			t.Errorf("%s: accepted", name)
		}
	}
	null := core.Value{Fields: []core.Value{{}}}
	list := func(flag uint64, next core.Value) core.Value {
		return core.Value{Fields: []core.Value{{Word: flag}, {Fields: []core.Value{{Word: 5}, next}}}}
	}
	p := evalLoad(t, "./testdata/linked", ".", "Node.Len")
	if _, err := core.EvalFuel(p, []core.Value{list(1, null)}, 5); err != nil {
		t.Fatal(err)
	}
	for name, v := range map[string]core.Value{
		"empty": {}, "word": {Word: 1, Fields: null.Fields}, "flag": list(2, null), "nil with a value": list(0, null), "no end": list(1, core.Value{}),
		"short node": {Fields: []core.Value{{Word: 1}, {Fields: []core.Value{{}}}}},
	} {
		if _, err := core.EvalFuel(p, []core.Value{v}, 5); err == nil {
			t.Errorf("%s: accepted", name)
		}
	}
}

// Validate checks how a function calls itself.
func TestRecursionValidation(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for name, change := range map[string]func(p *core.Program){
		"no fuel of its own": func(p *core.Program) { p.OwnFuel = false },
		"not recursive":      func(p *core.Program) { p.Recursive = false },
		"loop":               func(p *core.Program) { p.Step, p.Slots = p.Entry, []string{"int"} },
		"writable":           func(p *core.Program) { p.Writable = true },
		"other inputs":       func(p *core.Program) { p.Inputs = append(p.Inputs, "int") },
		"other results":      func(p *core.Program) { p.Results = []string{"bool"} },
	} {
		p := evalLoad(t, "./testdata/linked", ".", "Fact")
		if !p.Recursive || !p.OwnFuel || core.Validate(p) != nil {
			t.Fatal("no valid recursion")
		}
		if change(p); core.Validate(p) == nil {
			t.Errorf("%s: accepted", name)
		}
	}
}
