package generics

import (
	"encoding/json"
	"fmt"
	"reflect"
	"strconv"
	"testing"
)

// encode writes a number or Boolean as one word in two's complement, and a
// string as its bytes.
func encode(v reflect.Value) []uint64 {
	switch v.Kind() {
	case reflect.Bool:
		if v.Bool() {
			return []uint64{1}
		}
		return []uint64{0}
	case reflect.Int:
		return []uint64{uint64(v.Int())}
	case reflect.Uint8:
		return []uint64{v.Uint()}
	case reflect.String:
		out := []uint64{}
		for i := range v.Len() {
			out = append(out, uint64(v.String()[i]))
		}
		return out
	}
	panic(v.Kind())
}

// TestNativeGenerics prints compiled Go observations for the differential test
// in internal/core.
func TestNativeGenerics(t *testing.T) {
	for _, s := range []string{"", "a", "ab", "b", "bab", "abab", "ba\xffb", "abb"} {
		for name, f := range map[string]any{
			"Found": Found, "Place": Place, "Alike": Alike, "Highest": Highest, "Between": Between, "Least": Least,
			"Copied": Copied, "Popped": Popped, "Swapped": Swapped, "Opened": Opened, "Kept": Kept, "Wrapped": Wrapped, "Written": Written,
		} {
			row := struct {
				Name  string
				Arg   []uint64
				Out   [][]uint64
				Panic bool
			}{Name: name, Arg: encode(reflect.ValueOf(s))}
			for _, r := range reflect.ValueOf(f).Call([]reflect.Value{reflect.ValueOf(s)}) {
				row.Out = append(row.Out, encode(r))
			}
			data, err := json.Marshal(row)
			if err != nil {
				t.Fatal(err)
			}
			fmt.Printf("generics/%d %s\n", strconv.IntSize, data)
		}
	}
}

// TestNamed shows what the contract of Named says about real Go.
func TestNamed(t *testing.T) {
	s := Set[string]{map[string]struct{}{"x": {}, "y": {}}}
	if !Named(s, "x", "y") || Named(s, "x", "z") || Named(Set[string]{}, "x", "x") {
		t.Fatal("wrong members")
	}
}
