package settings

import (
	"encoding/json"
	"fmt"
	"math"
	"reflect"
	"strconv"
	"testing"
	"time"
)

// encode writes a value as the model sees it. A pointer is a flag and what it
// points to.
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
			fields = append(fields, encode(v.Field(i)))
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
	fmt.Printf("settings/%d %s\n", strconv.IntSize, data)
}

// TestNativeSettings prints compiled Go observations for the differential test in
// internal/core.
func TestNativeSettings(t *testing.T) {
	numbers := []*int64{nil, Of(math.MinInt64), Of(-1), new(int64), Of(6), Of(math.MaxInt64)}
	yes, no, name, empty, wait := true, false, "é job", "", 5*time.Millisecond
	settings := []*Settings{
		nil, {},
		{Retries: numbers[3], Name: &name, Strict: &yes, Wait: &wait, Limit: 9},
		{Retries: numbers[5], Name: &empty, Strict: &no, Wait: new(time.Duration)},
		{Name: &name, Limit: -4},
	}
	for i, p := range numbers {
		observe("Must", Must, p)
		observe("High", High, p)
		observe("Level.High", (*Level).High, (*Level)(p))
		observe("Default", Default, p)
		observe("Copied", Copied, p, []*string{nil, &name, &empty}[i%3])
		for _, n := range []int64{math.MinInt64, 0, 1, 7, math.MaxInt64} {
			observe("Repeated", Repeated, p, n)
			for _, high := range numbers {
				observe("Clamp", Clamp, p, high, n)
			}
		}
		if p != nil {
			observe("Of", Of, *p)
			observe("Doubled", Doubled, *p)
			observe("Parsed", Parsed, *p)
			observe("Filled", Filled, *p, "a")
		}
	}
	for n := range len(numbers) + 1 {
		observe("Sum", Sum, numbers[:n])
	}
	observe("Zero", Zero)
	for _, s := range settings {
		observe("Settings.GetRetries", (*Settings).GetRetries, s)
		observe("Settings.LimitRef", (*Settings).LimitRef, s)
		observe("Limit", Limit, s)
		if s == nil {
			continue
		}
		observe("Title", Title, *s)
		observe("Delay", Delay, *s)
		observe("Strict", Strict, *s)
		for _, over := range settings[1:] {
			observe("Merge", Merge, *s, *over)
		}
	}
}

// TestStale shows why the model rejects a store after the address was kept.
func TestStale(t *testing.T) {
	if Stale(7) != 8 || StaleField(Settings{Limit: 7}) != 8 {
		t.Fatal("expected the pointer to see the store")
	}
}
