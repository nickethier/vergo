package methods

import (
	"encoding/json"
	"fmt"
	"slices"
	"strconv"
	"testing"
)

// row is one compiled call. A state lists the modeled fields in order, with a
// string as its bytes.
type row struct {
	Name          string
	Before, After [][]uint64
	Args          [][]uint64
	Out           []uint64
	Panic         bool
}

func one[N ~int | ~uint16 | ~uint64](x N) []uint64 { return []uint64{uint64(x)} }

func list[N ~byte | ~uint16 | ~uint64](xs []N) []uint64 {
	out := make([]uint64, len(xs))
	for i, x := range xs {
		out[i] = uint64(x)
	}
	return out
}

func flag(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func (s *Set) state() [][]uint64 {
	return [][]uint64{list(s.words), one(s.size), list([]byte(s.name))}
}

func (c *Counter) state() [][]uint64 {
	return [][]uint64{list(c.hits[:]), one(c.total), list([]byte(c.label))}
}

type receiver interface{ state() [][]uint64 }

func show(t *testing.T, name string, r receiver, args [][]uint64, call func() []uint64) {
	out := row{Name: name, Before: r.state(), Args: args}
	func() {
		defer func() { out.Panic = recover() != nil }()
		out.Out = call()
	}()
	out.After = r.state()
	data, err := json.Marshal(out)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("methods/%d %s\n", strconv.IntSize, data)
}

// TestNativeMethods prints compiled Go observations for the differential test
// in internal/core.
func TestNativeMethods(t *testing.T) {
	for _, base := range []Set{
		{},
		{words: []uint64{1 << 63, 5}, size: 128, name: "s"},
		{words: []uint64{1<<64 - 1, 2, 3}, size: 3},
		{words: []uint64{9}, size: 200, name: "é"},
	} {
		s := &base
		show(t, "Set.Name", s, nil, func() []uint64 { return list([]byte(s.Name())) })
		show(t, "Set.Shape", s, nil, func() []uint64 { n, empty := s.Shape(); return []uint64{uint64(n), flag(empty)} })
		show(t, "Set.Words", s, nil, func() []uint64 { return s.Words() })
		show(t, "Set.Sum", s, nil, func() []uint64 { return []uint64{s.Sum()} })
		for _, i := range []int{-1, 0, 1, 2, 63, 64, 66, 127, 128} {
			show(t, "Set.Has", s, [][]uint64{one(i)}, func() []uint64 { return []uint64{flag(s.Has(i))} })
		}
		for _, n := range []int{-1, 0, 1, 5} {
			show(t, "Set.Matches", s, [][]uint64{one(n)}, func() []uint64 { return one(s.Matches(n)) })
		}
		for _, words := range [][]uint64{nil, {4, 5}} {
			next := base
			show(t, "Set.Load", &next, [][]uint64{list(words)}, func() []uint64 { next.Load(words); return nil })
		}
	}
	for _, base := range []Counter{
		{},
		{hits: [4]uint16{1, 2, 3, 65535}, total: -3, label: "c"},
		{hits: [4]uint16{65535, 0, 7, 0}, total: int(^uint(0) >> 1), label: "\xff"},
	} {
		for _, i := range []int{-1, 0, 3, 4} {
			c := base
			show(t, "Counter.AddTwice", &c, [][]uint64{one(i), {40000}}, func() []uint64 { return one(c.AddTwice(i, 40000)) })
		}
		for _, label := range []string{"", "new"} {
			c := base
			show(t, "Counter.Rename", &c, [][]uint64{list([]byte(label))}, func() []uint64 { return []uint64{flag(c.Rename(label) != nil)} })
		}
		for _, max := range []int{-3, 0, 2} {
			c := base
			show(t, "Counter.FillTo", &c, [][]uint64{one(max)}, func() []uint64 { return one(c.FillTo(max)) })
		}
		for _, n := range []int{-5, 1, 9} {
			c := base
			show(t, "Counter.Order", &c, [][]uint64{one(n)}, func() []uint64 {
				last, total := c.Order(n)
				return []uint64{uint64(last), uint64(total)}
			})
		}
		c := base
		show(t, "Counter.Reset", &c, nil, func() []uint64 { c.Reset(); return nil })
	}
}

// TestSharedMemory shows why the model rejects Mix. The array that add writes
// can be the memory that the argument points to.
func TestSharedMemory(t *testing.T) {
	var c Counter
	if got := c.Mix(c.hits[:]); got != 5 {
		t.Fatalf("the argument does not share memory with the array: %d", got)
	}
	words := []uint64{1}
	var s Set
	s.Load(words)
	if !slices.Equal(s.Words(), words) {
		t.Fatal("Load lost its argument")
	}
}
