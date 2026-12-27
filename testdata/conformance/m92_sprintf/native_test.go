package sprintf

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

type row struct {
	Name    string
	In, Out []string // Strings as "s" and hexadecimal bytes, others as written in Go.
	Panic   bool
}

// TestNativeSprintf prints compiled Go observations for the differential test
// in internal/core.
func TestNativeSprintf(t *testing.T) {
	words := func(values []any) (out []string) {
		for _, v := range values {
			switch v := v.(type) {
			case string:
				out = append(out, fmt.Sprintf("s%x", v))
			case Kind:
				out = append(out, fmt.Sprintf("s%x", string(v)))
			case Level:
				out = append(out, strconv.Itoa(int(v)))
			case error:
				out = append(out, "true")
			case nil:
				out = append(out, "false")
			default:
				out = append(out, fmt.Sprint(v))
			}
		}
		return out
	}
	show := func(name string, out []any, in ...any) {
		data, err := json.Marshal(row{Name: name, In: words(in), Out: words(out)})
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("sprintf/%d %s\n", strconv.IntSize, data)
	}
	texts := []string{"", "a", ":", "%", "%s", "%d%", "é", "\xff\x00", "a longer text\n"}
	for _, a := range texts {
		for _, b := range texts {
			show("Key", []any{Key(a, b)}, a, b)
		}
	}
	numbers := []int{0, 1, -1, 9, 10, -10, 99, 100, 12345, 1<<31 - 1, -1 << 31, math.MaxInt, math.MinInt}
	for i, n := range numbers {
		kind := texts[i%len(texts)]
		show("Label", []any{Label(Kind(kind), n)}, Kind(kind), n)
		show("Page", []any{Page(kind, uint16(n))}, kind, uint16(n))
		show("Next", []any{Next(uint32(n))}, uint32(n))
		show("Number", []any{Number(Level(n))}, Level(n))
		// The test reads its inputs as signed numbers.
		show("Widths", []any{Widths(int8(n), uint8(n), int64(n), uint64(n)>>1)}, int8(n), uint8(n), int64(n), uint64(n)>>1)
		show("Date", []any{Date(n, uint8(n))}, n, uint8(n))
		show("Cells", []any{Cells(int64(n), uint16(n))}, int64(n), uint16(n))
		text, err := Both(n)
		show("Both", []any{text, err}, n)
		for _, m := range []int{0, -1, 10} {
			show("Same", []any{Same(n, m)}, n, m)
		}
	}
	for _, ns := range [][]int16{{}, {0}, {-32768, 32767, 5}} {
		show("Pairs", []any{Pairs(ns)}, ns)
	}
	show("Constant", []any{Constant()})
}
