package collections

import (
	"encoding/json"
	"fmt"
	"testing"
)

type observation struct {
	Name          string
	Index         int
	Value         uint64
	Before, After []uint64
	Read          uint64
	Panic         bool
}

func observe(name string, i int) (row observation) {
	v := ^Sample(0)
	row = observation{Name: name, Index: i, Value: uint64(v)}
	a := Pair{3, 7}
	defer func() { row.Panic = recover() != nil }()
	if name == "Replace" {
		original, b := Replace(a, i, v)
		row.Before = []uint64{uint64(original[0]), uint64(original[1])}
		a = b
	} else {
		row.Read = uint64(Share(a[:], i, v))
	}
	row.After = []uint64{uint64(a[0]), uint64(a[1])}
	return
}

func TestNative(t *testing.T) {
	for _, name := range []string{"Replace", "Share"} {
		for i := -1; i <= 2; i++ {
			data, err := json.Marshal(observe(name, i))
			if err != nil {
				t.Fatal(err)
			}
			fmt.Printf("collection: %s\n", data)
		}
	}
}
