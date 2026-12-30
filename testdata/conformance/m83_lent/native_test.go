package lent

import (
	"encoding/json"
	"fmt"
	"reflect"
	"strconv"
	"testing"
)

// encode writes a number or Boolean as one word in two's complement, a string or
// slice as a list, and a struct as the words of its fields.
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
			out = append(out, encode(v.Field(i))...)
		}
		return out
	case reflect.Interface:
		return encode(reflect.ValueOf(!v.IsNil()))
	}
	panic(v.Kind())
}

// observe prints one compiled call. For a pointer it adds what the call left.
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
		if v := reflect.ValueOf(arg); v.Kind() == reflect.Pointer {
			row.Out = append(row.Out, encode(v))
		}
	}()
	data, err := json.Marshal(row)
	if err != nil {
		panic(err)
	}
	fmt.Printf("lent/%d %s\n", strconv.IntSize, data)
}

// TestNativeLent prints compiled Go observations for the differential test in
// internal/core.
func TestNativeLent(t *testing.T) {
	for _, data := range [][]byte{nil, {7}, {200, 100}, {1, 2, 3}, {0x80, 0}, {5, 0x81, 1, 9}, {0xff, 0xff, 0xff, 1}} {
		for name, f := range map[string]any{
			"Payload": Payload, "Ends": Ends, "Number": Number, "Own": Own, "Read": Read,
			"Empty": Empty, "Again": Again, "Odd": Odd, "Checked": Checked, "Shared": Shared,
		} {
			observe(name, f, data)
		}
		for _, at := range []int{-1, 0, 1, 4} {
			observe("Drain", Drain, &Cursor{data, at})
		}
	}
}

// TestShared shows that both names of a struct lent twice are for one struct.
func TestShared(t *testing.T) {
	if Shared(nil) != 2 {
		t.Fatal("expected both names to change the same struct")
	}
}
