package joins

import (
	"encoding/json"
	"fmt"
	"runtime"
	"strconv"
	"strings"
	"testing"
)

func TestNative(t *testing.T) {
	type observation struct {
		Name         string
		Args, Values []int
		Panicked     bool
	}
	var rows []observation
	record := func(name string, args []int, fn func() []int) {
		row := observation{Name: name, Args: args}
		defer func() {
			if p := recover(); p != nil {
				err, ok := p.(runtime.Error)
				if !ok || !strings.Contains(err.Error(), "divide by zero") {
					panic(p)
				}
				row.Panicked = true
			}
			rows = append(rows, row)
		}()
		row.Values = fn()
	}
	for _, x := range []int{-1, 0, 1, 11, 12, 23, 24, 25} {
		record("D12", []int{x}, func() []int { return []int{D12(x)} })
		record("D24", []int{x}, func() []int { return []int{D24(x)} })
	}
	for _, xy := range [][2]int{{-1, 0}, {0, 3}, {0, 2}, {3, 0}, {4, 2}, {1, -1}, {3, int(^uint(0) >> 1)}} {
		x, y := xy[0], xy[1]
		for name, fn := range map[string]func(int, int) int{"Early": Early, "JoinFault": JoinFault, "Nested": Nested} {
			record(name, []int{x, y}, func() []int { return []int{fn(x, y)} })
		}
	}
	for _, x := range []int{-2, 5} {
		for _, n := range []int{0, 1, 3} {
			record("Swap", []int{x, 7, n}, func() []int { a, b := Swap(x, 7, n); return []int{a, b} })
		}
	}
	data, err := json.Marshal(rows)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("joins/%d: %s\n", strconv.IntSize, data)
}
