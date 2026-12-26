package times

import (
	"encoding/json"
	"fmt"
	"reflect"
	"strconv"
	"testing"
	"time"
)

// encode writes a value as the words of its fields. It leaves out the fields
// that have no model, such as the location of a time.
func encode(v reflect.Value) []uint64 {
	switch v.Kind() {
	case reflect.Bool:
		if v.Bool() {
			return []uint64{1}
		}
		return []uint64{0}
	case reflect.Int, reflect.Int64:
		return []uint64{uint64(v.Int())}
	case reflect.Uint64:
		return []uint64{v.Uint()}
	case reflect.Pointer:
		if v.Type().Elem().Kind() != reflect.Struct || v.IsNil() || v.Type() == reflect.TypeFor[*time.Location]() {
			return nil
		}
		return encode(v.Elem())
	case reflect.Func:
		return nil
	case reflect.Struct:
		var out []uint64
		for i := range v.NumField() {
			out = append(out, encode(v.Field(i))...)
		}
		return out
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
	fmt.Printf("times/%d %s\n", strconv.IntSize, data)
}

var (
	now   = time.Now()
	day   = time.Date(2026, 1, 2, 3, 4, 5, 6, time.FixedZone("far", 3600))
	times = []time.Time{
		{}, day, day.Add(time.Second), day.Add(-999999999), now, now.Add(1), now.Add(-time.Hour),
		now.Round(0), time.Unix(1<<62, 999999999), time.Unix(-1<<62, 0),
		now.Add(1<<63 - 1), // moves the seconds and drops the clock
	}
	spans = []time.Duration{0, 1, -1, time.Second, -time.Hour, 1<<63 - 1, -1 << 63}
)

// TestNativeTimes prints compiled Go observations for the differential test in
// internal/core.
func TestNativeTimes(t *testing.T) {
	for i, a := range times {
		for j, b := range times {
			if i != j && (i+j)%3 != 0 {
				continue // a third of the pairs has times with and without a clock on both sides
			}
			q := Query{a, Token{b, spans[(i+j)%len(spans)]}}
			for name, f := range map[string]any{
				"Expired": Expired, "Left": Left, "Unset": Unset, "Order": Order, "Same": Same, "Later": Later,
				"Extended": Extended, "UTC": UTC, "Local": Local, "Stamp": Stamp,
				"Periods": Periods,
			} {
				observe(name, f, q)
			}
			observe("Token.Deadline", Token.Deadline, q.Token)
			observe("Query.Renew", (*Query).Renew, &q)
			observe("Limiter.Allow", (*Limiter).Allow, &Limiter{a, b, spans[(i+j)%len(spans)], i - 1})
		}
	}
	for _, count := range []int{0, 1, -3} {
		observe("Meter.Mean", (*Meter).Mean, &Meter{7, count})
		observe("Job.Reset", (*Job).Reset, &Job{Runs: count, Done: func() {}, next: &Job{}})
		observe("Chained", Chained, count)
	}
}
