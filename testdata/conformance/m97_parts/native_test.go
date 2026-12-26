package parts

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
	fmt.Printf("parts/%d %s\n", strconv.IntSize, data)
}

// TestNativeParts prints compiled Go observations for the differential test in
// internal/core.
func TestNativeParts(t *testing.T) {
	for _, data := range [][]byte{{}, {7}, {200, 100}, {1, 2, 3}, {0x80, 0, 9, 4}, {5, 0x81, 1, 9, 255}} {
		for name, f := range map[string]any{"Deep": Deep, "Local": Local, "Handed": Handed, "Number": Number, "Again": Again} {
			observe(name, f, data)
		}
		for _, at := range []int{0, 1, 4} {
			for _, count := range []int{-1, 0, 2} {
				for name, f := range map[string]any{
					"Decoder.Next": (*Decoder).Next, "Decoder.Pair": (*Decoder).Pair, "Decoder.Rewind": (*Decoder).Rewind,
					"Decoder.Two": (*Decoder).Two, "Decoder.Then": (*Decoder).Then, "Decoder.Mixed": (*Decoder).Mixed,
					"Decoder.Sum": (*Decoder).Sum,
				} {
					observe(name, f, &Decoder{Cursor{data, at}, count})
				}
			}
		}
	}
}

// TestNativeNil prints calls for nil and for another pointer. Go checks the outer
// pointer before the call, even if the method would not use its receiver.
func TestNativeNil(t *testing.T) {
	for name, f := range map[string]func(*Decoder) string{
		"Decoder.Present": func(d *Decoder) string { return fmt.Sprintf(`{"bool":%t}`, d.Present()) },
		"Decoder.Limit":   func(d *Decoder) string { return fmt.Sprintf(`{"int":"%d"}`, d.Limit()) },
	} {
		for input, d := range map[string]*Decoder{
			`{"nil":{"fields":[{"fields":[{"list":[]},{"int":"0"}]},{"int":"0"}]}}`:       nil,
			`{"to":{"fields":[{"fields":[{"list":["7","9"]},{"int":"1"}]},{"int":"2"}]}}`: {Cursor{[]byte{7, 9}, 1}, 2},
		} {
			out := ""
			func() {
				defer func() { recover() }()
				out = f(d)
			}()
			fmt.Printf("nil/%d {\"name\":%q,\"args\":[%s],\"out\":[%s],\"panic\":%t}\n", strconv.IntSize, name, input, out, out == "")
		}
	}
}

// TestSame shows why both arguments cannot be parts of one struct.
func TestSame(t *testing.T) {
	b, c := &Both{A: Cursor{At: 3}}, &Both{A: Cursor{At: 3}, B: Cursor{At: 3}}
	b.Same()
	c.Copy()
	if b.A.At != 0 || c.A.At != 4 {
		t.Fatal("expected a different result for one struct with two names")
	}
}
