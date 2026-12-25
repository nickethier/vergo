package variadic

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

type list struct{ List []any }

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
	}
	return fmt.Sprint(v)
}

// TestNativeVariadic prints compiled Go observations for the differential test
// in internal/core.
func TestNativeVariadic(t *testing.T) {
	show := func(name string, fuel int, out []any, in ...any) {
		r := row{Name: name, Fuel: fuel}
		for _, v := range in {
			r.In = append(r.In, encode(reflect.ValueOf(v)))
		}
		for _, v := range out {
			r.Out = append(r.Out, encode(reflect.ValueOf(v)))
		}
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("variadic/%d %s\n", strconv.IntSize, data)
	}
	outs := func(out ...any) []any { return out }
	for _, xs := range [][]int{nil, {}, {0}, {math.MaxInt, 1}, {-5, 5, math.MinInt}} {
		name, size := Buffer("log", xs...)
		show("Buffer", 0, outs(name, size), "log", xs)
		name, size = Spread("", xs)
		show("Spread", 0, outs(name, size), "", xs)
		show("Sum", len(xs)+1, outs(Sum(2, xs...)), 2, xs)
	}
	for _, name := range []string{"", "\xff", "main"} {
		same, size := Plain(name)
		show("Plain", 0, outs(same, size), name)
		for _, n := range []int{math.MinInt, 0, 7} {
			same, size := Sized(name, n)
			show("Sized", 0, outs(same, size), name, n)
		}
		for _, env := range []string{"", "x", "main"} {
			fuel := 3
			if name != "" {
				fuel = 1
			} else if env != "" {
				fuel = 2
			}
			show("Name", fuel, outs(Name(name, env)), name, env)
		}
	}
	for _, c := range []struct {
		names []string
		fuel  int
	}{{nil, 1}, {[]string{""}, 2}, {[]string{"", "a", "b"}, 2}, {[]string{"b", ""}, 1}, {[]string{"", ""}, 3}} {
		show("FirstSet", c.fuel, outs(FirstSet(c.names...)), c.names)
	}
	limits := []Limit{{0, 10, false}, {-5, 7, true}}
	for x, fuel := range map[int]int{-1: 1, 0: 3, 7: 2, 8: 2, 11: 1} {
		show("Allowed", fuel, outs(Allowed(x, limits...)), x, limits)
		show("Allowed", 1, outs(Allowed(x)), x, []Limit(nil))
	}
	for x, fuel := range map[int]int{math.MinInt: 1, 0: 3, 6: 3, 7: 2, 100: 2, 101: 1} {
		show("Within", fuel, outs(Within(x, 7)), x, 7)
	}
	for _, a := range []int{math.MinInt, -1, 0, math.MaxInt} {
		for _, b := range []int{math.MinInt, 0, 1, math.MaxInt} {
			show("Total", 4, outs(Total(a, b)), a, b)
		}
	}
	for _, a := range []uint8{0, 1, 255} {
		show("Tail", 0, outs(Tail(a, 1)), a, uint8(1))
		show("Rest", 0, outs(Rest(a)), a, []uint8(nil))
		show("Rest", 0, outs(Rest(a, 9, a)), a, []uint8{9, a})
	}
	for l, fuel := range map[Level]int{3: 1, 4: 2, 5: 3} {
		show("High", fuel, outs(High(l)), int(l))
		show("Level.In", 1, outs(l.In()), int(l), []int(nil))
	}
}

// TestSharedArguments shows what the rejected probe Clear guards against.
func TestSharedArguments(t *testing.T) {
	names := []string{"a"}
	Clear(names...)
	if names[0] != "" {
		t.Error("the caller does not see the change")
	}
	Clear("a") // This changes only a hidden slice.
}
