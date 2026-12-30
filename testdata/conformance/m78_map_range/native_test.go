package visits

import (
	"encoding/json"
	"fmt"
	"math"
	"reflect"
	"slices"
	"strconv"
	"testing"
)

type row struct {
	Name string
	In   []any // strings are in hexadecimal, after an x, and a struct is a list
	Out  []any
	Fuel int // the visits to the loop header
}

type (
	list    struct{ List []any }
	entries struct{ Map []any }
)

func encode(v reflect.Value) any {
	if m, ok := v.Interface().(entries); ok {
		return m
	}
	switch v.Kind() {
	case reflect.String:
		return fmt.Sprintf("x%x", v.String())
	case reflect.Struct:
		fields := []any{}
		for i := range v.NumField() {
			fields = append(fields, encode(v.Field(i)))
		}
		return fields
	case reflect.Slice:
		l := list{[]any{}}
		for i := range v.Len() {
			l.List = append(l.List, encode(v.Index(i)))
		}
		return l
	case reflect.Map:
		m := entries{[]any{}}
		for i := v.MapRange(); i.Next(); {
			m.Map = append(m.Map, []any{encode(i.Key()), encode(i.Value())})
		}
		return m
	}
	return fmt.Sprint(v)
}

// inOrder lists the entries of m with keys first, which a loop saw in that
// order. The rest follow in any order.
func inOrder[K comparable, V any](m map[K]V, keys ...K) entries {
	list := entries{[]any{}}
	add := func(k K) {
		list.Map = append(list.Map, []any{encode(reflect.ValueOf(k)), encode(reflect.ValueOf(m[k]))})
	}
	for _, k := range keys {
		add(k)
	}
	for k := range m {
		if !slices.Contains(keys, k) {
			add(k)
		}
	}
	return list
}

// TestNativeVisits prints compiled Go observations for the differential test in
// internal/core.
func TestNativeVisits(t *testing.T) {
	show := func(name string, fuel int, out []any, in ...any) {
		r := row{Name: name, Fuel: fuel}
		for _, v := range in {
			r.In = append(r.In, encode(reflect.ValueOf(v)))
		}
		for _, v := range out {
			if err, ok := v.(error); ok || v == nil {
				v = err != nil
			}
			r.Out = append(r.Out, encode(reflect.ValueOf(v)))
		}
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("visits/%d %s\n", strconv.IntSize, data)
	}
	outs := func(out ...any) []any { return out }
	numbers := []map[string]int{
		nil, {}, {"a": 1}, {"a": 0}, {"a": math.MaxInt, "b": 1}, {"": -3, "a": 3, "b": 4, "é": -1}, {"a": math.MinInt, "c": -1, "d": 2},
	}
	for _, m := range numbers {
		show("Total", len(m)+1, outs(Total(m)), m)
		show("Either", len(m)+1, outs(Either(m, true)), m, true)
		show("Either", len(m)+1, outs(Either(m, false)), m, false)
		if len(m) != 0 { // Mean has no loop for an empty map.
			show("Mean", len(m)+1, outs(Mean(m)), m)
		}
		show("SameKeys", 2*len(m)+2, outs(SameKeys(m, m)), m, m)
		show("SameKeys", 1, outs(SameKeys(map[string]int{"z": 1, "y": 2}, m)), map[string]int{"z": 1, "y": 2}, m)
	}
	show("SameKeys", 2, outs(SameKeys(nil, numbers[4])), numbers[0], numbers[4])
	for _, m := range []map[string]uint8{nil, {"a": 0}, {"a": 255, "b": 254}, {"a": 1, "b": 7, "c": 7, "d": 0}} {
		show("Max", len(m)+1, outs(Max(m)), m)
	}
	for _, m := range []map[int16]int{nil, {1: 1}, {-1: 5, 0: math.MaxInt, math.MaxInt16: 1}} {
		show("AllPositive", len(m)+1, outs(AllPositive(m)), m)
	}
	for _, m := range []map[int16]int{{0: 0}, {-1: -5, 0: 0, math.MinInt16: math.MinInt}} {
		show("AllPositive", 1, outs(AllPositive(m)), m)
	}
	for _, m := range []map[string]bool{nil, {}, {"": false}, {"a": true, "b": true}} {
		show("Empty", 0, outs(Empty(m)), m)
		for _, known := range [][]string{nil, {"a"}, {"b", "x", "a"}} {
			show("Unknown", 1+len(m)*(len(known)+2), outs(Unknown(m, known)), m, known)
		}
	}
	// Go picks the order, so the list for the model follows what the loop saw.
	for range 5 {
		for _, s := range []Set{nil, {"": {}}, {"a": {}, "b": {}, "c": {}, "dd": {}}} {
			names := s.Names()
			show("Set.Names", len(s)+1, outs(names), inOrder(s, names...))
			show("Set.Weight", len(s)+1, outs(s.Weight()), s)
		}
		on := map[uint8]bool{0: true, 1: true, 128: true, 255: true}
		for _, n := range []int{-1, 0, 1, 3, 4, math.MaxInt} {
			keys := Some(on, n)
			show("Some", min(max(n, 0), len(on))+1, outs(keys), inOrder(on, keys...), n)
		}
		off := map[uint8]bool{3: false, 4: true, 5: false}
		show("Some", 4, outs(Some(off, 2)), off, 2)
		plans := map[int]Plan{1: {"one", 5}, 2: {"two", 5}, 3: {"three", 5}, 4: {"four", 4}}
		name, found := Smallest(plans, 5)
		first := map[string]int{"one": 1, "two": 2, "three": 3}[name]
		show("Smallest", len(plans)+1, outs(name, found), inOrder(plans, first), 5)
		name, found = Smallest(plans, 6)
		show("Smallest", len(plans)+1, outs(name, found), plans, 6)
	}
	show("None", 1, outs(None()))
	for _, m := range []map[string]int{nil, {"a": 7}, {"a": 1, "b": 2, "c": -4}} {
		for _, n := range []int{-1, 0, 3} {
			show("Repeated", 6, outs(Repeated(m, n)), m, n)
		}
		show("Nested", 6, outs(Nested(m)), m)
		show("TwoArguments", 6, outs(TwoArguments(m)), m)
	}
	show("Local", 6, outs(Local(5)), 5)
}

// TestOrderChanges shows what the rejected probes guard against.
func TestOrderChanges(t *testing.T) {
	m := map[string]int{"a": 1, "b": 2, "c": 3, "d": 4}
	changed := map[string]bool{}
	for range 1000 {
		changed["TwoCalls"] = changed["TwoCalls"] || !TwoCalls(m)
		changed["TwoLoops"] = changed["TwoLoops"] || !TwoLoops(m)
		changed["LoopThenCall"] = changed["LoopThenCall"] || !LoopThenCall(m)
		changed["LocalFirst"] = changed["LocalFirst"] || LocalFirst("a", "b") != LocalFirst("a", "b")
	}
	for _, name := range []string{"TwoCalls", "TwoLoops", "LoopThenCall", "LocalFirst"} {
		if !changed[name] {
			t.Errorf("%s: Go used the same order 1000 times", name)
		}
	}
}
