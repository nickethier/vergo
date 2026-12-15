package collections

import (
	"encoding/json"
	"fmt"
	"runtime"
	"strconv"
	"testing"
)

type observation struct {
	Name   string
	Input  []uint64
	Index  int
	Output []uint64 // one scalar or two flattened arrays
	Panic  bool
}

func words[T ~uint8 | ~uint16 | ~uint32 | ~uint64](xs []T) []uint64 {
	out := make([]uint64, len(xs))
	for i, x := range xs {
		out[i] = uint64(x)
	}
	return out
}

// Run in a separate Go process compiled for the target architecture.
func TestNativeCollections(t *testing.T) {
	var rows []observation
	observe := func(name string, input []uint64, i int, run func() []uint64) {
		row := observation{Name: name, Input: input, Index: i}
		defer func() {
			if r := recover(); r != nil {
				if _, ok := r.(runtime.Error); !ok {
					panic(r)
				}
				row.Panic = true
			}
			rows = append(rows, row)
		}()
		row.Output = run()
	}
	bytes := [4]byte{0, 255, 128, 1}
	shorts := [4]uint16{1, 65535, 32768, 256}
	ints := []uint32{0, 1<<32 - 1, 1 << 31, 1 << 16}
	longs := []uint64{1, 1<<64 - 1, 1 << 63, 1 << 32}
	for i := -1; i <= 4; i++ {
		observe("ByteAt", words(bytes[:]), i, func() []uint64 { return []uint64{uint64(ByteAt(bytes[:], i))} })
		observe("WordAt", words(shorts[:]), i, func() []uint64 { return []uint64{uint64(WordAt(shorts[:], i))} })
		observe("UInt32At", words(ints), i, func() []uint64 { return []uint64{uint64(UInt32At(ints, i))} })
		observe("UInt64At", longs, i, func() []uint64 { return []uint64{UInt64At(longs, i)} })
		observe("Replace", words(bytes[:]), i, func() []uint64 {
			before, after := Replace(bytes, i, 254)
			return append(words(before[:]), words(after[:])...)
		})
		observe("Swap", words(shorts[:]), i, func() []uint64 {
			before, after := Swap(shorts, i)
			return append(words(before[:]), words(after[:])...)
		})
	}
	observe("ByteAt", nil, 0, func() []uint64 { return []uint64{uint64(ByteAt(nil, 0))} })
	observe("WordAt", []uint64{}, 0, func() []uint64 { return []uint64{uint64(WordAt(shorts[:0], 0))} })
	data, err := json.Marshal(rows)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("collections/%d/: %s\n", strconv.IntSize, data)
}
