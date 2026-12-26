package sealed

import (
	"encoding/json"
	"fmt"
	"math"
	"reflect"
	"strconv"
	"testing"
)

// kinds lists the types that the model of a function has for an interface, in
// order. A nil entry means that the interface type has no model.
type kinds map[reflect.Type][]any

// encode writes a value as the model sees it. An interface is its Kind and a
// value for each listed type, of which only one means something.
func encode(v reflect.Value, known kinds) any {
	switch v.Kind() {
	case reflect.Interface:
		list, ok := known[v.Type()]
		if !ok {
			return nil
		}
		kind, alts := 255, []any{}
		if v.IsNil() {
			kind = 0
		}
		for i, x := range list {
			alt := reflect.Zero(reflect.TypeOf(x))
			if !v.IsNil() && v.Elem().Type() == alt.Type() {
				kind, alt = i+1, v.Elem()
			}
			alts = append(alts, encode(alt, known))
		}
		return map[string]any{"kind": kind, "alts": alts}
	case reflect.Bool:
		return map[string]any{"bool": v.Bool()}
	case reflect.Int, reflect.Int32, reflect.Int64:
		return map[string]any{"int": strconv.FormatInt(v.Int(), 10)}
	case reflect.Uint8:
		return map[string]any{"int": strconv.FormatUint(v.Uint(), 10)}
	case reflect.String:
		return map[string]any{"text": v.String()}
	case reflect.Slice:
		switch v.Type().Elem().Kind() {
		case reflect.Struct, reflect.Interface:
			items := []any{}
			for i := range v.Len() {
				items = append(items, encode(v.Index(i), known))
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
			return map[string]any{"nil": encode(reflect.Zero(v.Type().Elem()), known)}
		}
		return map[string]any{"to": encode(v.Elem(), known)}
	case reflect.Struct:
		fields := []any{}
		for i := range v.NumField() {
			fields = append(fields, encode(v.Field(i), known))
		}
		return map[string]any{"fields": fields}
	}
	panic(v.Kind())
}

// observe prints one compiled call.
func observe(name string, known kinds, f any, args ...any) {
	row := map[string]any{"name": name}
	fn := reflect.ValueOf(f)
	in := make([]reflect.Value, len(args))
	inputs := []any{}
	for i, a := range args {
		in[i] = reflect.New(fn.Type().In(i)).Elem()
		if a != nil {
			in[i].Set(reflect.ValueOf(a))
		}
		inputs = append(inputs, encode(in[i], known))
	}
	row["args"] = inputs
	func() {
		defer func() { row["panic"] = recover() != nil }()
		outputs := []any{}
		for _, r := range fn.Call(in) {
			outputs = append(outputs, encode(r, known))
		}
		row["out"] = outputs
	}()
	data, err := json.Marshal(row)
	if err != nil {
		panic(err)
	}
	fmt.Printf("sealed/%d %s\n", strconv.IntSize, data)
}

// TestNativeSealed prints compiled Go observations for the differential test in
// internal/core.
func TestNativeSealed(t *testing.T) {
	// The order of the names, each type before the pointer to it. A type switch
	// puts the types that it looks for first.
	var noSquare *square
	var noRect *rect
	var noDot *dot
	shapes := reflect.TypeFor[shape]()
	named := kinds{shapes: {noDot, noRect, square{}, noSquare}}
	values := []shape{
		nil, square{Side: 3}, square{Side: math.MaxInt64}, &square{Side: -4}, noSquare,
		&rect{W: 2, H: 5, Label: "é"}, &rect{W: math.MinInt64, H: -1}, noRect, &dot{}, noDot,
	}
	for i, s := range values {
		observe("Area", named, Area, s)
		observe("Name", named, Name, s)
		observe("AreaOr", named, AreaOr, s, int64(-7))
		observe("Tag", kinds{shapes: {square{}, noRect, noDot, noSquare}}, Tag, s)
		observe("Wide", kinds{shapes: {noRect, noDot, square{}, noSquare}}, Wide, s)
		observe("Larger", named, Larger, s, values[(i+3)%len(values)])
		observe("Larger", named, Larger, s, values[(i+4)%len(values)])
		observe("part.Cost", named, part.Cost, part{int64(i) - 2, s})
		observe("Total", named, Total, []shape{values[1], s})
		observe("Largest", named, Largest, []shape{s, values[5], nil, s})
	}
	some := []shape{values[1], values[3], values[5], values[8], values[9], values[2]}
	for n := range len(some) + 1 {
		observe("Total", named, Total, some[:n])
		observe("Largest", named, Largest, some[:n])
	}
	for _, n := range []int64{math.MinInt64, 0, 5} {
		observe("NewSquare", kinds{shapes: {square{}, noDot, noRect, noSquare}}, NewSquare, n)
	}
	observe("Four", nil, Four)
	paids := reflect.TypeFor[paid]()
	for _, p := range []paid{nil, Cash{}, &Cash{}, (*Cash)(nil), &Card{Limit: -9}, (*Card)(nil)} {
		observe("Paid", kinds{paids: {(*Card)(nil), Cash{}, (*Cash)(nil)}}, Paid, p)
		observe("Known", kinds{paids: {Cash{}}}, Known, p)
	}
	for _, p := range []plan{nil, Plan{7}, &Plan{8}} {
		observe("ExportedType", kinds{reflect.TypeFor[plan](): {Plan{}, (*Plan)(nil)}}, ExportedType, p)
	}
}
