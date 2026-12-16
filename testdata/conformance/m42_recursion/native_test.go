package recursion

import (
	"encoding/json"
	"fmt"
	"strconv"
	"testing"
)

func TestNativeRecursion(t *testing.T) {
	emit := func(name string, args []uint64, visits int, run func() uint8) {
		row := struct {
			Name   string
			Args   []uint64
			Visits int
			Result uint8
			Panic  bool
		}{Name: name, Args: args, Visits: visits}
		defer func() {
			row.Panic = recover() != nil
			data, err := json.Marshal(row)
			if err != nil {
				t.Fatal(err)
			}
			fmt.Printf("recursion/%d %s\n", strconv.IntSize, data)
		}()
		row.Result = run()
	}
	bit := func(b bool) uint8 {
		if b {
			return 1
		}
		return 0
	}
	for _, n := range []uint8{0, 1, 2, 7, 255} {
		emit("Even", []uint64{uint64(n)}, int(n)+1, func() uint8 { return bit(Even(n)) })
		emit("Odd", []uint64{uint64(n)}, int(n)+1, func() uint8 { return bit(Odd(n)) })
	}
	xs := []uint64{1, 4, 4, 9}
	for _, c := range []struct {
		key    uint64
		lo, hi uint8
		visits int
	}{
		{1, 0, 0, 1}, {0, 0, 4, 4}, {4, 0, 4, 4}, {5, 0, 4, 3}, {10, 0, 4, 3}, {4, 2, 4, 3}, {10, 0, 6, 2},
	} {
		emit("Search", append([]uint64{c.key, uint64(c.lo), uint64(c.hi)}, xs...), c.visits, func() uint8 { return Search(xs, c.key, c.lo, c.hi) })
	}
}
