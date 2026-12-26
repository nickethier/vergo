package tally

import (
	"encoding/json"
	"fmt"
	"math"
	"reflect"
	"strconv"
	"testing"
)

// encode writes a number or Boolean as one word in two's complement, a string or
// slice as a list, and a struct as the words of its modeled fields.
func encode(v reflect.Value) []uint64 {
	switch v.Kind() {
	case reflect.Bool:
		if v.Bool() {
			return []uint64{1}
		}
		return []uint64{0}
	case reflect.Int, reflect.Int64:
		return []uint64{uint64(v.Int())}
	case reflect.String:
		return encode(reflect.ValueOf([]byte(v.String())))
	case reflect.Uint8, reflect.Uint64:
		return []uint64{v.Uint()}
	case reflect.Slice:
		out := []uint64{}
		for i := range v.Len() {
			out = append(out, encode(v.Index(i))...)
		}
		return out
	case reflect.Pointer:
		return encode(v.Elem())
	case reflect.Struct:
		var out []uint64
		for i := range v.NumField() {
			if v.Type().Field(i).Name != "notes" {
				out = append(out, encode(v.Field(i))...)
			}
		}
		return out
	case reflect.Interface:
		return encode(reflect.ValueOf(!v.IsNil()))
	}
	panic(v.Kind())
}

// observe prints one compiled call.
func observe(name string, f any, arg any) {
	row := struct {
		Name  string
		Arg   []uint64
		Out   [][]uint64
		Panic bool
	}{Name: name, Arg: encode(reflect.ValueOf(arg))}
	func() {
		defer func() { row.Panic = recover() != nil }()
		for _, r := range reflect.ValueOf(f).Call([]reflect.Value{reflect.ValueOf(arg)}) {
			row.Out = append(row.Out, encode(r))
		}
	}()
	data, err := json.Marshal(row)
	if err != nil {
		panic(err)
	}
	fmt.Printf("tally/%d %s\n", strconv.IntSize, data)
}

// TestNativeTally prints compiled Go observations for the differential test in
// internal/core.
func TestNativeTally(t *testing.T) {
	for _, s := range []string{"", "a", "!", "ab!", "!a!b", "()", ")(", "(()", "(())!"} {
		observe("Scan", Scan, s)
		observe("Balanced", Balanced, s)
		observe("Two", Two, s)
		observe("Fill", Fill, s)
		observe("Clean", Clean, s)
		observe("Whole", Whole, s)
		observe("First", First, s)
	}
	for _, n := range []int64{math.MinInt64, -1, 0, 1, 2, 3, 4, math.MaxInt64} {
		observe("Built", Built, n)
		observe("Opened", Opened, n)
		observe("Countdown", Countdown, max(n, -2))
		observe("Rows", Rows, n)
	}
	for _, xs := range [][]int64{nil, {1}, {1, 2, 1}, {-1}, {0, 3}, {math.MaxInt64, 1}} {
		observe("Sum", Sum, xs)
	}
	for _, data := range [][]byte{nil, {7}, {200, 100}, {1, 2, 3}, {0x80}, {0xff, 0xff, 0xff, 0xff, 0xff, 1}} {
		observe("Number", Number, data)
		observe("Small", Small, data)
		observe("Read", Read, data)
		observe("Total", Total, data)
	}
	for _, xs := range [][]int{nil, {1}, {2, 0, 1, 2}, {-1}, {0, 3}} {
		observe("Votes", Votes, xs)
	}
}

// TestSwapped shows why a loop cannot keep one struct for each variable.
func TestSwapped(t *testing.T) {
	if Swapped(1) != 1 || Swapped(2) != 1 {
		t.Fatal("expected each pass to change the other struct")
	}
}
