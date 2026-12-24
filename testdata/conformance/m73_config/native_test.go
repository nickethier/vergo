package config

import (
	"encoding/json"
	"fmt"
	"math"
	"reflect"
	"strconv"
	"testing"
)

// encode writes a value as the model sees it. A pointer is a flag and a struct,
// and a struct leaves out the fields without a model.
func encode(v reflect.Value) any {
	switch v.Kind() {
	case reflect.Bool:
		return map[string]any{"bool": v.Bool()}
	case reflect.Int64:
		return map[string]any{"int": strconv.FormatInt(v.Int(), 10)}
	case reflect.String:
		return map[string]any{"text": v.String()}
	case reflect.Slice:
		if v.Type().Elem().Kind() == reflect.Pointer {
			items := []any{}
			for i := range v.Len() {
				items = append(items, encode(v.Index(i)))
			}
			return map[string]any{"items": items}
		}
		out := []string{}
		for i := range v.Len() {
			out = append(out, strconv.FormatInt(v.Index(i).Int(), 10))
		}
		return map[string]any{"list": out}
	case reflect.Pointer:
		if v.IsNil() {
			return map[string]any{"nil": encode(reflect.Zero(v.Type().Elem()))}
		}
		return map[string]any{"to": encode(v.Elem())}
	case reflect.Struct:
		fields := []any{}
		for i := range v.NumField() {
			if name := v.Type().Field(i).Name; name != "labels" && name != "parent" && name != "Kids" {
				fields = append(fields, encode(v.Field(i)))
			}
		}
		return map[string]any{"fields": fields}
	}
	panic(v.Kind())
}

// observe prints one compiled call.
func observe(name string, f any, args ...any) {
	row := map[string]any{"name": name}
	in := make([]reflect.Value, len(args))
	inputs := []any{}
	for i, a := range args {
		in[i] = reflect.ValueOf(a)
		inputs = append(inputs, encode(in[i]))
	}
	row["args"] = inputs
	func() {
		defer func() { row["panic"] = recover() != nil }()
		outputs := []any{}
		for _, r := range reflect.ValueOf(f).Call(in) {
			outputs = append(outputs, encode(r))
		}
		row["out"] = outputs
	}()
	data, err := json.Marshal(row)
	if err != nil {
		panic(err)
	}
	fmt.Printf("config/%d %s\n", strconv.IntSize, data)
}

// TestNativeConfig prints compiled Go observations for the differential test in
// internal/core.
func TestNativeConfig(t *testing.T) {
	limits := []*Limit{nil, {}, {Max: 5, Unit: "s"}, {Max: -3}, {Max: math.MaxInt64, Unit: "kg"}}
	configs := []*Config{nil, {}}
	for i, l := range limits {
		configs = append(configs, &Config{N: int64(i), Limit: l, Spare: Limit{Max: 4}, Items: []int64{1, 9, -2}[:i%4], labels: map[string]string{"a": "b"}})
	}
	configs[3].parent = configs[2]
	numbers := []int64{math.MinInt64, 0, 2, 5, math.MaxInt64}
	for _, c := range configs {
		observe("Config.GetN", (*Config).GetN, c)
		observe("Config.GetLimit", (*Config).GetLimit, c)
		observe("Max", Max, c)
		observe("Strict", Strict, c)
		observe("Late", Late, c)
		observe("Spare", Spare, c)
		observe("Total", Total, c)
		for _, n := range numbers {
			observe("Clamp", Clamp, c, n)
			observe("Within", Within, c, n)
			observe("Default", Default, c, n)
			observe("Unguarded", Unguarded, c, n)
			if c != nil {
				observe("ByValue", ByValue, *c, n)
			}
		}
	}
	for _, a := range limits {
		observe("Limit.GetMax", (*Limit).GetMax, a)
		observe("Unit", Unit, a)
		observe("Copy", Copy, a)
		for _, b := range limits {
			observe("Either", Either, a, b)
		}
	}
	for n := range len(limits) + 1 {
		observe("Busy", Busy, limits[:n])
		observe("Known", Known, limits[:n])
		observe("Present", Present, limits[:n])
		observe("FirstMax", FirstMax, limits[n/2:n])
	}
	lists := []*List{nil, {}, {Head: &Int{Low: true, Abs: 3}, Items: []int64{4, 5}, Exp: -2}}
	for i, n := range numbers {
		observe("Listed", Listed, lists[i%3], n)
		observe("Built", Built, n)
		observe("Updated", Updated, n)
		observe("Counted", Counted, n)
		observe("Maybe", Maybe, n)
		observe("Next", Next, n)
		observe("Leaf", Leaf, &Node{N: n, Kids: []*Node{nil}})
		observe("Unchecked", Unchecked, n)
	}
}

// TestStale shows why the model rejects a store after the address was used.
func TestStale(t *testing.T) {
	if Stale(7) != 7 {
		t.Fatal("expected the pointer to see the store")
	}
}
