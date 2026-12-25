package shelf

import (
	"encoding/json"
	"fmt"
	"math"
	"reflect"
	"strconv"
	"testing"
)

// encode writes a value as the model sees it. A pointer is a flag and what it
// points to. A field without a model is left out.
func encode(v reflect.Value) any {
	switch v.Kind() {
	case reflect.Interface: // An error is only a flag.
		return map[string]any{"bool": !v.IsNil()}
	case reflect.Bool:
		return map[string]any{"bool": v.Bool()}
	case reflect.Int64:
		return map[string]any{"int": strconv.FormatInt(v.Int(), 10)}
	case reflect.String:
		return map[string]any{"text": v.String()}
	case reflect.Slice:
		if v.Type().Elem().Kind() != reflect.Int64 {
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
			if v.Field(i).Kind() != reflect.Map {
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
	fmt.Printf("shelf/%d %s\n", strconv.IntSize, data)
}

// TestNativeShelf prints compiled Go observations for the differential test in
// internal/core.
func TestNativeShelf(t *testing.T) {
	a, b := &Item{ID: 1, Price: 5, Name: "pen", labels: map[string]string{"ink": "blue"}}, &Item{ID: 2, Price: -3, Name: "é"}
	c, d := &Item{ID: 1, Price: 5, Name: "other"}, &Item{ID: math.MinInt64, Price: math.MaxInt64}
	shelves := [][]*Item{nil, {}, {a}, {a, b, c}, {b, a}, {d, c}, {c, d, a, b}, {a, nil, b}, {nil}}
	for _, items := range shelves {
		s := &Shelf{items, 5}
		observe("Cheapest", Cheapest, items)
		observe("Dearer", Dearer, items)
		observe("Shelf.All", (*Shelf).All, s)
		observe("Shelf.Below", (*Shelf).Below, s)
		for _, id := range []int64{1, 2, 3, math.MinInt64} {
			observe("Find", Find, items, id)
			observe("Lookup", Lookup, items, id)
			observe("PriceOf", PriceOf, items, id)
			observe("Shelf.Get", (*Shelf).Get, s, id)
			observe("Shelf.Has", (*Shelf).Has, s, id)
		}
	}
	x, y, z := Tag{4, 1}, Tag{-2, 8}, Tag{4, 8}
	for _, tags := range [][]Tag{nil, {}, {x}, {x, y, z}, {z, y, x}, {y, x}, {{math.MaxInt64, math.MinInt64}, x}} {
		observe("Heaviest", Heaviest, tags)
		observe("Latest", Latest, tags)
		observe("Lightest", Lightest, tags)
		observe("Raised", Raised, tags)
		observe("Combined", Combined, tags)
		for _, order := range []int64{1, 8, 9} {
			observe("Element", Element, tags, order)
		}
	}
	low, high, zero := int64(math.MinInt64), int64(9), int64(0)
	for _, ps := range [][]*int64{nil, {nil}, {&high}, {nil, &high, &zero, nil}, {&zero, &low, &high}, {&low, &low}} {
		observe("Smallest", Smallest, ps)
	}
}

// TestShared shows why the model rejects a store after the address was kept.
func TestShared(t *testing.T) {
	tags := []Tag{{Order: 1}, {Order: 2}}
	if Reused(tags).Order != 2 || Overwritten(tags) != 7 || Emptied(3).Weight != 3 {
		t.Fatal("expected the pointer to see the store")
	}
	if last := Latest([]Tag{{Order: 2}, {Order: 1}}); last.Order != 2 {
		t.Fatal("expected a new variable on each pass")
	}
}
