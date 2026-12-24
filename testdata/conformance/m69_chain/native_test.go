package chain

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

// row is one compiled call. A query in Args or Out lists limit, skip, bad and
// the length of name, which the model test rebuilds. Integers are in two's
// complement.
type row struct {
	Name string
	Recv []uint64 // the receiver, if there is one
	Args []int64
	Out  []uint64 // the final receiver or the result
}

func state(q *Query) []uint64 {
	bad := uint64(0)
	if q.bad {
		bad = 1
	}
	return []uint64{uint64(q.limit), uint64(q.skip), bad, uint64(len(q.name))}
}

func show(t *testing.T, r row) {
	data, err := json.Marshal(r)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("chain/%d %s\n", strconv.IntSize, data)
}

// TestNativeChain prints compiled Go observations for the differential test in
// internal/core. It also checks that each method returns its receiver.
func TestNativeChain(t *testing.T) {
	values := []int64{math.MinInt64, -1, 0, 1, 7, 10, math.MaxInt64}
	for _, start := range []Query{{}, {limit: 3, skip: -4, name: "aa", bad: true}} {
		method := func(name string, args []int64, call func(*Query) *Query) {
			q := start
			before := state(&q)
			if call(&q) != &q {
				t.Fatalf("%s returned another pointer", name)
			}
			show(t, row{name, before, args, state(&q)})
		}
		for _, x := range values {
			method("Query.Limit", []int64{x}, func(q *Query) *Query { return q.Limit(x) })
			method("Query.Skip", []int64{x}, func(q *Query) *Query { return q.Skip(x) })
			method("Query.Both", []int64{x}, func(q *Query) *Query { return q.Both(x) })
			for _, y := range values {
				method("Query.Page", []int64{x, y}, func(q *Query) *Query { return q.Page(x, y) })
			}
		}
		method("Query.Clear", nil, func(q *Query) *Query { q.Clear(); return q })
	}
	for _, x := range values {
		show(t, row{"Build", nil, []int64{x}, state(Build(x))})
		show(t, row{"Field", nil, []int64{x}, []uint64{uint64(Field(x))}})
		if !Alias(x) {
			t.Fatal("Alias is false")
		}
		show(t, row{"Alias", nil, []int64{x}, []uint64{1}})
		for _, y := range values {
			show(t, row{"Total", nil, []int64{x, y}, []uint64{uint64(Total(x, y))}})
		}
	}
}
