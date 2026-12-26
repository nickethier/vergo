package core_test

import (
	"fmt"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/tally"
)

// Compare compiled Go, the evaluator and both Lean definitions for functions
// that fill maps of their own.
func TestBuiltMaps(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	compareFunctions(t, "./testdata/tally", map[string]any{
		"Count": tally.Count, "Dedup": tally.Dedup, "Unique": tally.Unique, "ByName": tally.ByName,
		"NewSet": func(names []string) tally.Set { return tally.NewSet(names...) }, "Self": tally.Self,
		"Merge": tally.Merge, "Invert": tally.Invert, "Literal": tally.Literal, "Copied": tally.Copied, "Forget": tally.Forget, "Return": tally.Return,
		"Distinct": tally.Distinct, "TwoSum": tally.TwoSum, "Until": tally.Until, "Kinds": tally.Kinds, "Sums": tally.Sums, "Levels": tally.Levels,
		"Or": tally.Or, "Chosen": tally.Chosen, "Both": tally.Both, "Swap": tally.Swap, "Narrow": tally.Narrow, "Structs": tally.Structs,
		"Next": tally.Next, "Totals": tally.Totals, "CountOf": tally.CountOf, "Later": tally.Later,
	}, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[string]():
			return []string{"", "a", "b"}
		case reflect.TypeFor[bool]():
			return []bool{false, true}
		case reflect.TypeFor[[]string]():
			return [][]string{nil, {"a"}, {"b", "", "a", "b"}, {"a", "a", "c", "b", "a"}}
		case reflect.TypeFor[[]tally.User]():
			return [][]tally.User{nil, {{}}, {{Name: "a", Age: 1}, {Name: "b", Age: -2}, {Name: "a", Age: 3}}}
		case reflect.TypeFor[map[string]int]():
			return []map[string]int{nil, {"a": 5}, {"": 0, "a": -1, "c": 7}}
		case reflect.TypeFor[[]int]():
			return [][]int{nil, {1}, {2, 1, 2}, {3, 0, -1, 3, 4}}
		}
		return []int{0, 3}
	})
}

// mapInput is the list for a map argument. It repeats a key, and the second
// entry must not count.
func mapInput(v reflect.Value) (core.Value, string) {
	entries, terms := mapEntries(v)
	if n := len(entries); n > 1 {
		entries = append(entries, core.Value{Fields: []core.Value{entries[0].Fields[0], entries[n-1].Fields[1]}})
		key, _, _ := strings.Cut(terms[0], ", ")
		_, elem, _ := strings.Cut(terms[n-1], ", ")
		terms = append(terms, key+", "+elem)
	}
	return core.Value{Fields: entries}, "[" + strings.Join(terms, ", ") + "]"
}

// mapEntries needs keys that have no comma in Lean, which short strings do not.
func mapEntries(v reflect.Value) (entries []core.Value, terms []string) {
	for i := v.MapRange(); i.Next(); {
		key, keyTerm := encodeValue(i.Key())
		elem, elemTerm := encodeValue(i.Value())
		entries = append(entries, core.Value{Fields: []core.Value{key, elem}})
		terms = append(terms, "("+keyTerm+", "+elemTerm+")")
	}
	return entries, terms
}

func returnsMap(f reflect.Type) bool {
	for i := range f.NumOut() {
		if f.Out(i).Kind() == reflect.Map {
			return true
		}
	}
	return false
}

// sameResults is sameValues for results that can be maps. The order of the
// entries and those that an earlier one hides do not count.
func sameResults(f reflect.Type, got, want []core.Value) bool {
	if len(got) != f.NumOut() || len(got) != len(want) {
		return false
	}
	for i := range got {
		if f.Out(i).Kind() != reflect.Map {
			if !sameValues(got[i:i+1], want[i:i+1]) {
				return false
			}
			continue
		}
		lookup := func(m, key core.Value) *core.Value {
			for _, e := range m.Fields {
				if sameValues(e.Fields[:1], []core.Value{key}) {
					return &e.Fields[1]
				}
			}
			return nil
		}
		for _, e := range want[i].Fields {
			if v := lookup(got[i], e.Fields[0]); v == nil || !sameValues([]core.Value{*v}, e.Fields[1:]) {
				return false
			}
		}
		if slices.ContainsFunc(got[i].Fields, func(e core.Value) bool { return lookup(want[i], e.Fields[0]) == nil }) {
			return false // The model has another key.
		}
	}
	return true
}

const sameMapLean = `
def sameMap {α β : Type} [BEq α] [DecidableEq β] (got want : List (α × β)) : Bool :=
  want.all (fun e => got.lookup e.1 == some e.2) && (got.map Prod.fst).eraseDups.length == want.length
`

// mapResultExample checks a call that returns maps in Lean. pattern has %s in
// place of the results.
func mapResultExample(probes *strings.Builder, f reflect.Type, input, pattern, separator string, want []string) {
	if probes.Len() == 0 {
		probes.WriteString(sameMapLean)
	}
	var names, checks []string
	for i, x := range want {
		name := fmt.Sprintf("r%d", i)
		names = append(names, name)
		if f.Out(i).Kind() == reflect.Map {
			checks = append(checks, fmt.Sprintf("sameMap %s %s", name, x))
		} else {
			checks = append(checks, fmt.Sprintf("decide (%s = %s)", name, x))
		}
	}
	other := " | _ => false"
	if !strings.HasPrefix(pattern, ".") && !strings.HasPrefix(pattern, "some") {
		other = "" // The model has no other outcome.
	}
	for _, fn := range []string{"implementation", "interpreted"} {
		fmt.Fprintf(probes, "\nexample : (match %s %s with | %s => %s%s) = true := by decide\n",
			fn, input, fmt.Sprintf(pattern, strings.Join(names, separator)), strings.Join(checks, " && "), other)
	}
}

// A map has one list in the model, so it must not change after it got a second
// name. A list also has an order that Go does not promise.
func TestBuiltMapBoundary(t *testing.T) {
	const suite = "../../testdata/conformance/m99_built_maps"
	const late, local, order, isNil = "map that changes after", "expected a local or nil map", "range over a map that is not a parameter", "cannot tell from an empty map"
	const storage = "unsupported local storage or address use"
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]string{
		"AfterCall": late, "AfterPick": late, "AfterGeneric": late, "AfterPair": late, "AfterWrap": late, "AfterSelf": late, "AfterValue": late,
		"AfterCallInLoop": "expected a direct scalar helper", "InStruct": late, "InStructLoop": late, "ThroughStruct": local, "InCopy": local, "InList": storage,
		"InInterface": late, "InMethodValue": late, "Converted": late, "Chosen": late, "WrittenChoice": local, "Previous": late, "Restarted": local,
		"Swapped": local, "Lazy": isNil, "Captured": "expected a direct scalar helper", "Deferred": "scalar capture", "Cleared": storage, "Address": storage,
		"Write": local, "Remove": local, "Empty": local, "WriteCopy": local, "WriteResult": local, "Config.Raise": local, "Raised": local,
		"FirstOwn": order, "FirstInCall": order, "FirstResult": order, "SameFirst": order, "MergeSelf": "range over more than once",
		"NilResult": isNil, "NilSame": isNil,
	} {
		if _, err := core.Load(suite, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got %v", name, err)
		}
	}
}

func TestBuiltMapAssumption(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]bool{"Count": true, "Literal": true, "Both": true, "Or": true, "Dedup": false, "Distinct": false, "CountOf": false} {
		p := evalLoad(t, "./testdata/tally", ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			if got := core.ModelAssumptions([]*core.Program{p})[core.BuiltMapsAssumptionKey] != ""; got != want {
				t.Errorf("%s: got %v", name, got)
			}
		}
	}
}

// Validate accepts a deletion only from a map and with a key of its type.
func TestBuiltMapValidation(t *testing.T) {
	number := func() *core.Expr { return &core.Expr{Op: "const", Type: "int", Value: "0"} }
	for name, change := range map[string]func(p *core.Program, e *core.Expr){
		"key type":     func(_ *core.Program, e *core.Expr) { e.Args[1] = number() },
		"no key":       func(_ *core.Program, e *core.Expr) { e.Args = e.Args[:1] },
		"nil key":      func(_ *core.Program, e *core.Expr) { e.Args[1] = nil },
		"another key":  func(_ *core.Program, e *core.Expr) { e.Args = append(e.Args, e.Args[1]) },
		"no map":       func(_ *core.Program, e *core.Expr) { e.Args = nil },
		"nil map":      func(_ *core.Program, e *core.Expr) { e.Args[0] = nil },
		"not a map":    func(_ *core.Program, e *core.Expr) { e.Args[0] = e.Args[1] },
		"swapped":      func(_ *core.Program, e *core.Expr) { slices.Reverse(e.Args) },
		"map type":     func(_ *core.Program, e *core.Expr) { e.Type = "map[string]uint8" },
		"map key type": func(_ *core.Program, e *core.Expr) { e.Type = "map[int]int" },
		"bad map type": func(_ *core.Program, e *core.Expr) { e.Type = "map[[2]uint8]int" },
		"scalar type":  func(_ *core.Program, e *core.Expr) { e.Type = "int" },
		"other map": func(_ *core.Program, e *core.Expr) {
			e.Args[0] = &core.Expr{Op: "const", Type: "map[string]bool", Value: "[]"}
		},
		"result":       func(p *core.Program, _ *core.Expr) { p.Results[0] = "map[string]bool" },
		"scalar":       func(p *core.Program, _ *core.Expr) { p.Results[0] = "int" },
		"unknown elem": func(p *core.Program, _ *core.Expr) { p.Results[0] = "map[string]record:missing" },
		"slot": func(p *core.Program, _ *core.Expr) {
			p.Slots[slices.Index(p.Slots, "map[string]int")] = "map[string]bool"
		},
	} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, "./testdata/tally", ".", "Forget")
			e := findOp(reflect.ValueOf(p), "map-delete")
			if e == nil || core.Validate(p) != nil {
				t.Fatal("no valid deletion")
			}
			change(p, e)
			if core.Validate(p) == nil {
				t.Error("accepted")
			}
		})
	}
}
