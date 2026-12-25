package cache

import (
	"encoding/json"
	"fmt"
	"math"
	"reflect"
	"strconv"
	"testing"
)

type row struct {
	Name  string
	In    []uint64 // Used, Limit, Hits, Misses, n or two versions
	Out   uint64
	State []uint64
}

func modeled(c *Cache) []uint64 {
	return []uint64{c.Used, c.Limit, c.Stats.Hits, uint64(c.Stats.Misses)}
}

func word(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

// variants returns caches that agree on the modeled fields. The others are
// zero, unrelated, or point back into the receiver.
func variants(in []uint64) []*Cache {
	fresh := func() *Cache {
		return &Cache{Used: in[0], Limit: in[1], Stats: Stats{Hits: in[2], Misses: uint32(in[3])}}
	}
	other, loop := fresh(), fresh()
	elsewhere := uint64(41)
	other.lock, other.next, other.watch = make(chan struct{}), &Cache{Used: 9}, &elsewhere
	other.onEvict = func(uint64) { panic("called") }
	other.Stats.log, other.entries = [][]string{{"a"}, {"b"}}, map[string]uint64{"x": 1}
	loop.next, loop.watch = loop, &loop.Used
	loop.onEvict = func(n uint64) { loop.Used = n }
	return []*Cache{fresh(), other, loop}
}

// skipped identifies the contents of every field without a model.
func skipped(c *Cache) []any {
	return []any{c.lock, c.next, reflect.ValueOf(c.onEvict).Pointer(), c.watch, len(c.entries), len(c.Stats.log)}
}

// TestNativeReceivers prints compiled Go observations for the differential
// test in internal/core. Receivers that agree on the modeled fields must give
// the same observation, and no call may change a skipped field.
func TestNativeReceivers(t *testing.T) {
	show := func(r row) {
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("receivers/%d %s\n", strconv.IntSize, data)
	}
	const top = math.MaxUint64
	for _, in := range [][]uint64{{0, 0, 0, 0, 0}, {0, 0, 5, 6, 1}, {3, 10, 1, 2, 7}, {3, 10, 1, 2, 8}, {11, 10, 0, 0, 0}, {top, top, top, math.MaxUint32, 1}, {0, top, top, 0, top}, {1, top, 0, math.MaxUint32, top}} {
		for name, call := range map[string]func(*Cache) uint64{
			"Cache.Remaining": (*Cache).Remaining,
			"Cache.Full":      func(c *Cache) uint64 { return word(c.Full()) },
			"Cache.Take":      func(c *Cache) uint64 { return word(c.Take(in[4])) },
		} {
			var first row
			for i, c := range variants(in) {
				before := skipped(c)
				r := row{Name: name, In: in, Out: call(c), State: modeled(c)}
				if !reflect.DeepEqual(before, skipped(c)) {
					t.Fatalf("%s(%v) changed a skipped field in variant %d", name, in, i)
				}
				if i == 0 {
					first = r
				} else if !reflect.DeepEqual(r, first) {
					t.Fatalf("%s(%v) depends on skipped fields: %+v, want %+v", name, in, r, first)
				}
			}
			show(first)
		}
	}
	text := "v1"
	for _, in := range [][]uint64{{0, 0, 0, 0}, {1, 2, 1, 1}, {1, 2, 1, 2}, {2, 0, 1, top}, {1, top, 2, 0}, {top, top, top, 0}} {
		v, w := Version{Major: in[0], Minor: in[1]}, Version{Major: in[2], Minor: in[3]}
		out := v.Newer(w)
		v.pre[0], w.original = "rc1", &text
		if v.Newer(w) != out {
			t.Fatalf("Newer(%v) depends on skipped fields", in)
		}
		show(row{Name: "Version.Newer", In: in, Out: word(out)})
	}
}
