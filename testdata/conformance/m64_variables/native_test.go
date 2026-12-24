package variables

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
	"time"
)

type row struct {
	Name  string
	In    []any // strings are in hexadecimal, after an x, and a Plan is a list
	Out   []any
	Fuel  int // the visits to the loop header
	Panic bool
}

// TestNativeVariables prints compiled Go observations for the differential test
// in internal/core.
func TestNativeVariables(t *testing.T) {
	show := func(name string, fuel int, call func() []any, in ...any) {
		r := row{Name: name, Fuel: fuel}
		words := func(values []any) (out []any) {
			for _, v := range values {
				switch v := v.(type) {
				case string:
					out = append(out, fmt.Sprintf("x%x", v))
				case error:
					out = append(out, "true")
				case nil:
					out = append(out, "false")
				case Plan:
					out = append(out, []string{fmt.Sprintf("x%x", v.Name), fmt.Sprint(v.Seats), fmt.Sprint(v.Trial)})
				case time.Duration:
					out = append(out, fmt.Sprint(int64(v)))
				case Level:
					out = append(out, fmt.Sprint(int8(v)))
				default:
					out = append(out, fmt.Sprint(v))
				}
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
		fmt.Printf("variables/%d %s\n", strconv.IntSize, data)
	}
	for _, s := range []string{"", "free", "Free", "fre", "freeX", "team", "old", "\xff", "é"} {
		show("Find", 0, func() []any { p, ok := Find(s); return []any{p, ok} }, s)
		show("Seats", 0, func() []any { n, err := Seats(s); return []any{n, err} }, s)
		show("Aliases", 0, func() []any { n, missing := Aliases(s); return []any{n, missing} }, s)
	}
	show("Unset", 0, func() []any { name, none, n, ok := Unset("a"); return []any{name, none, n, ok} }, "a")
	for _, l := range []Level{-128, -2, -1, 0, 1, 2, 127} {
		show("Level.String", 0, func() []any { return []any{l.String()} }, l)
		for _, by := range []Level{0, 1, -1, 127, -128} {
			show("Level.Shift", 0, func() []any { return []any{l.Shift(by)} }, l, by)
		}
	}
	for _, i := range []int{math.MinInt, -1, 0, 1, 2, 3, 4, 5, 256, math.MaxInt} {
		show("Weekday", 0, func() []any { return []any{Weekday(i)} }, i)
		show("Fee", 0, func() []any { return []any{Fee(i)} }, i)
	}
	for _, i := range []uint8{0, 3, 4, 5, 255} {
		show("Weekdays", 0, func() []any { day, n, none := Weekdays(i); return []any{day, n, none} }, i)
	}
	for _, d := range []time.Duration{math.MinInt64, 0, 5*time.Second - 1, 5 * time.Second, math.MaxInt64} {
		show("Settings", 0, func() []any {
			short, name, seats, verbose, at, by := Settings(d)
			return []any{short, name, seats, verbose, at, by}
		}, d)
	}
	for s, fuel := range map[string]int{"EUR": 1, "USD": 2, "GBP": 3, "": 4, "EU": 4, "gbp": 4} {
		show("Known", fuel, func() []any { return []any{Known(s)} }, s)
	}
	for _, n := range []int{math.MinInt, 0, 1, 2, 20, 21, 300, 301, math.MaxInt} {
		show("Capacity", 4, func() []any { return []any{Capacity(n)} }, n)
	}
	for _, n := range []int{math.MinInt, -1, 0, 200, 201, 404, math.MaxInt} {
		show("Remote", 0, func() []any { return []any{Remote(n)} }, n)
	}
}

// TestVariablesChange shows what the rejected probes guard against.
func TestVariablesChange(t *testing.T) {
	changed := func(name string, change func(), read func() int) {
		before := read()
		change()
		if read() == before {
			t.Errorf("%s: the variable did not change", name)
		}
	}
	element := func(read func(int) int) func() int { return func() int { return read(0) } }
	entry := func(read func(string) int) func() int { return func() int { return read("a") } }
	changed("written", Write, entry(ReadWritten))
	changed("deleted", Delete, entry(ReadDeleted))
	changed("cleared", Clear, entry(ReadCleared))
	changed("replaced", Replace, entry(ReadReplaced))
	changed("returned", func() { Return()[0] = 9 }, element(ReadReturned))
	changed("sorted", Sort, element(ReadSorted))
	changed("copied", Copy, element(ReadCopied))
	changed("aliased", Alias, element(ReadAliased))
	changed("nested", Nest, entry(ReadNested))
	changed("counted", Count, ReadCounted)
	changed("backing", Share, element(ReadBacking))
	if ReadStarted("a") != 9 || ReadShared(0) != 9 || ReadLicense() == "" {
		t.Error("started, shared or license did not change")
	}
	Append()
	if got := appended[:2][1]; got != 9 {
		t.Errorf("appended: got %d", got)
	}
}
