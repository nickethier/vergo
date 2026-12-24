package tables

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

type row struct {
	Name  string
	Text  string // the bytes of a string argument, in hexadecimal
	In    []string
	Out   []string
	Panic bool
}

// TestNativeTables prints compiled Go observations for the differential test in
// internal/core.
func TestNativeTables(t *testing.T) {
	show := func(name, text string, call func() []any, in ...any) {
		r := row{Name: name, Text: fmt.Sprintf("%x", text)}
		words := func(values []any) (out []string) {
			for _, v := range values {
				out = append(out, fmt.Sprint(v))
			}
			return out
		}
		r.In = words(in)
		func() {
			defer func() { r.Panic = recover() != nil }()
			r.Out = words(call())
		}()
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("tables/%d %s\n", strconv.IntSize, data)
	}
	for _, m := range []int{math.MinInt, -1, 0, 1, 11, 12, 256, math.MaxInt} {
		show("Days", "", func() []any { return []any{Days(m)} }, m)
	}
	for _, m := range []uint{0, 11, 12, 256, math.MaxInt, math.MaxInt + 1, math.MaxInt + 12, math.MaxUint} {
		show("DaysWord", "", func() []any { return []any{DaysWord(m)} }, m)
	}
	for _, x := range []uint8{0, 31, 32, 63, 64, 160, 191, 192, 224, 255} {
		show("Marked", "", func() []any { return []any{Marked(x)} }, x)
	}
	for _, kind := range []int{-1, 0, 1, 2, 3, 4} {
		for _, b := range []byte{0, '0', '9', 'A', 'Z', 'a', 'z', 255} {
			show("In", "", func() []any { return []any{In(kind, b)} }, kind, b)
		}
	}
	for _, n := range []int{-1, 0, 1, 2, 6, 8, 9} {
		show("Marks", "", func() []any { return []any{Marks(n)} }, n)
	}
	for _, s := range []string{
		"", "a", "\x7f!", "\x80", "\xc0\x80", "\xc2", "\xc2\x80", "\xc2A", "é", "\xe0\x9f\x80", "\xe0\xa0\x80", "€uro", "\xe2\x82",
		"\xed\x9f\xbf", "\xed\xa0\x80", "\xef\xbf\xbd", "\xf0\x8f\x80\x80", "\xf0\x90\x80\x80", "😀", "\xf4\x8f\xbf\xbf", "\xf4\x90\x80\x80", "\xf5\x80\x80\x80", "\xff",
	} {
		show("First", s, func() []any { r, n := First(s); return []any{r, n} })
	}
	for _, x := range []uint64{0, 1, 2, 3, 40, 1 << 31, 1 << 32, 1 << 63, math.MaxUint64, 0xfffffffffffff000} {
		show("Lowest", "", func() []any { return []any{Lowest(x)} }, x)
		show("Mix", "", func() []any { return []any{Mix(x, 5)} }, x, 5)
		show("Step", "", func() []any { return []any{Step(x, 200)} }, x, 200)
		for _, k := range []int{math.MinInt, -65, -1, 0, 1, 31, 63, 64, 65, math.MaxInt} {
			show("Spin", "", func() []any { return []any{Spin(x, k)} }, x, k)
		}
	}
}

// TestTablesChange shows what the rejected probes guard against.
func TestTablesChange(t *testing.T) {
	Write(0)
	Replace()
	*element() = 9
	whole()[0] = 9
	box[int]{}.set()
	change()
	SetField()
	for name, read := range map[string]func(int) uint8{
		"written": ReadWritten, "replaced": ReadReplaced, "started": ReadStarted, "pointed": ReadPointed,
		"sliced": ReadSliced, "generic": ReadGeneric, "captured": ReadCaptured, "field": ReadField,
	} {
		if read(0) == 1 {
			t.Errorf("%s: the table did not change", name)
		}
	}
}
