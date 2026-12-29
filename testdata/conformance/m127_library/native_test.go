package library

import (
	"encoding/json"
	"fmt"
	"math"
	"math/big"
	"reflect"
	"strconv"
	"testing"
)

// encode writes a list of numbers as words in two's complement, and a string
// as its bytes.
func encode(v reflect.Value) []uint64 {
	out := []uint64{}
	switch v.Kind() {
	case reflect.Slice:
		for i := range v.Len() {
			out = append(out, encode(v.Index(i))...)
		}
	case reflect.String:
		for i := range v.Len() {
			out = append(out, uint64(v.String()[i]))
		}
	case reflect.Bool:
		if v.Bool() {
			return []uint64{1}
		}
		return []uint64{0}
	default:
		return []uint64{uint64(v.Int())}
	}
	return out
}

// inputs has lists of numbers for the function number, characters of every
// length, and texts that are not UTF-8.
var inputs = []string{
	"", "n", "z0", "0z", "nzn0", "i5jn", "9876543210zn",
	"4n4z40n0i1j1234567890",
}

var probes = map[string]any{
	"Sorted": Sorted, "Copied": Copied, "Narrow": Narrow, "Compared": Compared, "Middle": Middle,
	"Ends": Ends, "Reversed": Reversed, "Turned": Turned, "Unique": Unique, "Runs": Runs,
	"SearchInt": SearchInt, "SearchString": SearchString, "SearchFloat": SearchFloat,
}

// TestNativeLibrary prints compiled Go observations for the differential test
// in internal/core.
func TestNativeLibrary(t *testing.T) {
	for _, s := range inputs {
		for name, f := range probes {
			row := struct {
				Name  string
				Arg   []uint64
				Out   [][]uint64
				Panic bool
			}{Name: name, Arg: encode(reflect.ValueOf(s))}
			func() {
				defer func() { row.Panic = recover() != nil }()
				for _, r := range reflect.ValueOf(f).Call([]reflect.Value{reflect.ValueOf(s)}) {
					row.Out = append(row.Out, encode(r))
				}
			}()
			data, err := json.Marshal(row)
			if err != nil {
				t.Fatal(err)
			}
			fmt.Printf("library/%d %s\n", strconv.IntSize, data)
		}
	}
}

// TestNativeOrder prints the smaller and the larger number of every pair of
// special values, as bits.
func TestNativeOrder(t *testing.T) {
	const sign, sign32 = 1 << 63, 1 << 31
	wide := []uint64{0, 1, 0x3ff << 52, 0x3ff<<52 + 1, 0x7fefffffffffffff, 0x7ff << 52, 0x7ff<<52 + 1, 0x7ff8 << 48}
	narrow := []uint32{0, 1, 0x3f800000, 0x3f800001, 0x7f7fffff, 0x7f800000, 0x7f800001, 0x7fc00000}
	for _, x := range wide {
		wide = append(wide, x|sign)
	}
	for _, x := range narrow {
		narrow = append(narrow, x|sign32)
	}
	show := func(name string, x, y, z uint64) {
		fmt.Printf("order/%d %s %d %d %d\n", strconv.IntSize, name, x, y, z)
	}
	for i := range wide {
		for j := range wide {
			x, y := math.Float64frombits(wide[i]), math.Float64frombits(wide[j])
			show("Least", wide[i], wide[j], math.Float64bits(Least(x, y)))
			show("Most", wide[i], wide[j], math.Float64bits(Most(x, y)))
			a, b := math.Float32frombits(narrow[i]), math.Float32frombits(narrow[j])
			show("Least32", uint64(narrow[i]), uint64(narrow[j]), uint64(math.Float32bits(Least32(a, b))))
			show("Most32", uint64(narrow[i]), uint64(narrow[j]), uint64(math.Float32bits(Most32(a, b))))
		}
	}
}

// TestNativeCharacters prints the ranges of characters for which each function
// is true, among all characters and a few numbers around them.
func TestNativeCharacters(t *testing.T) {
	functions := map[string]func(rune) bool{
		"print":   func(r rune) bool { ok, _ := Shown(r); return ok },
		"graphic": func(r rune) bool { _, ok := Shown(r); return ok },
		"kana":    Kana,
	}
	for name, f := range functions {
		before := false
		for r := rune(-2); r <= 0x110002; r++ {
			if ok := f(r); ok != before {
				fmt.Printf("characters %s %d\n", name, r)
				before = ok
			}
		}
	}
}

// TestNativeMaps prints what the functions with maps say about maps with the keys
// a, b, c and so on.
func TestNativeMaps(t *testing.T) {
	for n := range 4 {
		fees, dues, handlers, waiting, extras := map[string]*big.Int{}, map[string]chan int{}, map[string]func(string) error{}, map[int]chan int{}, map[string]any{}
		for i := range n {
			k := string(rune('a' + i))
			fees[k], dues[k], handlers[k], waiting[i], extras[k] = nil, nil, nil, nil, nil
			if i%2 == 0 {
				fees[k], dues[k], handlers[k], waiting[i], extras[k] = big.NewInt(7), make(chan int), func(string) error { return nil }, make(chan int), "x"
			}
		}
		if n == 0 {
			fees, dues, handlers = nil, nil, nil
		}
		odd, all := Waiting(waiting)
		count, extra := Extras(extras, "b")
		fmt.Printf("maps %d Fees.Count %d\n", n, Fees{fees, 5}.Count())
		fmt.Printf("maps %d Pays %d\n", n, encode(reflect.ValueOf(Pays(&Dues{By: dues}, "b")))[0])
		fmt.Printf("maps %d Bus.Handles %d\n", n, encode(reflect.ValueOf((&Bus{handlers, true}).Handles("b")))[0])
		fmt.Printf("maps %d Waiting %d %d\n", n, odd, all)
		fmt.Printf("maps %d Extras %d %d\n", n, count, encode(reflect.ValueOf(extra))[0])
	}
}
