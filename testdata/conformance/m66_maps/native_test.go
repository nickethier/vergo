package maps

import (
	"encoding/json"
	"fmt"
	"math"
	"reflect"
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

// TestNativeMaps prints compiled Go observations for the differential test in
// internal/core.
func TestNativeMaps(t *testing.T) {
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
		fmt.Printf("maps/%d %s\n", strconv.IntSize, data)
	}
	outs := func(out ...any) []any { return out }
	for _, env := range []map[string]string{
		nil, {}, {"DEV": "1"}, {"DEV": "0"}, {"DEV": ""}, {"dev": "1"}, {"DEV ": "1"},
		{"PORT": ""}, {"PORT": "9"}, {"PORT": "9", "DEV": "1", "HOST": "h"}, {"": "1"}, {"\xff": "\x00"},
	} {
		show("FromEnv", 0, outs(FromEnv(env)), env)
	}
	numbers := []map[string]int{nil, {}, {"a": 0}, {"a": math.MinInt}, {"b": 1, "": 2}, {"a": 3, "b": math.MaxInt, "é": -1}}
	for i, m := range numbers {
		for _, key := range []string{"", "a", "b", "A", "é", "\xc3"} {
			show("Get", 0, outs(Get(m, key, 7)), m, key, 7)
			other := numbers[(i+3)%len(numbers)]
			show("Either", 0, outs(Either(m, other, key)), m, other, key)
			show("Either", 0, outs(Either(m, m, key)), m, m, key)
			show("Pick", 0, outs(Pick(m, other, true, key)), m, other, true, key)
			show("Pick", 0, outs(Pick(m, other, false, key)), m, other, false, key)
		}
	}
	for _, name := range []string{"", "free", "team", "gone"} {
		for _, m := range []map[string]Plan{nil, {"free": {}}, {"free": {1, true}, "team": {math.MaxInt, false}}, {"": {-1, true}}} {
			n, err := Seats(m, name)
			show("Seats", 0, outs(n, err), m, name)
		}
		n, err := Team(name, 5)
		show("Team", 0, outs(n, err), name, 5)
		for _, s := range []Set{nil, {}, {"free": {}}, {"": {}, "team": {}}} {
			show("Set.Has", 0, outs(s.Has(name)), s, name)
		}
	}
	levels := map[Role]int32{0: 1, 1: math.MinInt32, 255: math.MaxInt32, 128: 0}
	for _, role := range []Role{0, 1, 128, 255} {
		for _, by := range []int{0, 1, -1, 256, 128, math.MinInt, math.MaxInt} {
			show("Can", 0, outs(Can(levels, role, by)), levels, role, by)
		}
		show("Can", 0, outs(Can(nil, role, 0)), map[Role]int32(nil), role, 0)
	}
	for _, m := range []map[bool]string{nil, {true: "yes"}, {false: "no", true: ""}} {
		show("Flag", 0, outs(Flag(m, true)), m, true)
		show("Flag", 0, outs(Flag(m, false)), m, false)
	}
	for _, m := range []map[int8]bool{nil, {}, {0: false}, {-128: true, 127: false, -1: true}} {
		n, empty := Size(m)
		show("Size", 0, outs(n, empty), m)
	}
	granted := map[string]bool{"read": true, "write": true, "admin": false}
	for _, c := range []struct {
		names []string
		fuel  int
	}{{nil, 1}, {[]string{"read"}, 2}, {[]string{"read", "write", "read"}, 4}, {[]string{"admin", "read"}, 1}, {[]string{"read", "gone"}, 2}} {
		show("All", c.fuel, outs(All(granted, c.names)), granted, c.names)
		show("All", 1, outs(All(nil, c.names)), map[string]bool(nil), c.names)
	}
	for _, names := range [][]string{nil, {"free"}, {"gone", "free", "free", ""}} {
		for _, s := range []Set{nil, {"free": {}}, {"": {}, "gone": {}}} {
			show("Set.Known", len(names)+1, outs(s.Known(names)), s, names)
		}
		for _, plans := range []map[string]Plan{nil, {"free": {3, true}, "gone": {-1, false}}, {"": {math.MaxInt, false}}} {
			show("Largest", len(names)+1, outs(Largest(plans, names)), plans, names)
		}
	}
	aliases := map[string]string{"a": "b", "b": "c", "c": "d", "d": "e", "x": "x", "y": ""}
	for name, fuel := range map[string]int{"a": 4, "b": 4, "c": 3, "d": 2, "e": 1, "x": 4, "y": 2, "": 1} {
		show("Resolve", fuel, outs(Resolve(aliases, name)), aliases, name)
		show("Resolve", 1, outs(Resolve(nil, name)), map[string]string(nil), name)
	}
	for _, key := range []string{"DEV", "PORT", "", "other"} {
		for _, value := range []string{"1", "", "80"} {
			show("Defaults", 0, outs(Defaults(key, value)), key, value)
		}
	}
	params := Params{{"a", "1"}, {"", "2"}, {"a", "3"}}
	for key, fuel := range map[string]int{"a": 1, "": 2, "b": 4} {
		show("Params.ByName", fuel, outs(params.ByName(key)), params, key)
		show("Params.ByName", 1, outs(Params(nil).ByName(key)), Params(nil), key)
	}
	show("None", 0, outs(None()))
}

// TestMapsAreShared shows what the rejected probes guard against.
func TestMapsAreShared(t *testing.T) {
	m := map[string]int{"a": 5}
	if Set1(m, "a"); m["a"] != 1 {
		t.Error("the caller does not see the new value")
	}
	Same(m)["a"] = 2
	if Delete(m, "b"); m["a"] != 2 {
		t.Error("the result is not the argument")
	}
	if Clear(m); len(m) != 0 {
		t.Error("the caller still has the entries")
	}
	if !IsNil(nil) || IsNil(m) {
		t.Error("nil and empty maps do not differ")
	}
}
