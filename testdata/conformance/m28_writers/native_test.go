package writers

import (
	"encoding/json"
	"fmt"
	"strconv"
	"testing"
)

func observe(a, b *Account, amount uint64) (result uint64, panicked bool) {
	defer func() { panicked = recover() != nil }()
	result = Transfer(a, b, amount)
	return
}

func TestNativeTransfer(t *testing.T) {
	for _, ids := range [][2]uint64{{0, 0}, {0, 2}, {1, 0}, {1, 1}, {1, 2}} {
		for _, v := range [][3]uint64{{7, 12, 3}, {0, 0, 1}, {1, ^uint64(0), 1}, {9, 5, 0}, {0, 2, ^uint64(0)}} {
			x, y := Account{v[0]}, Account{v[1]}
			objects := []*Account{nil, &x, &y}
			a, b := objects[ids[0]], objects[ids[1]]
			result, panicked := observe(a, b, v[2])
			if b == a && b != nil {
				y = x
			}
			row := struct {
				A, B, X, Y, Amount, Result, Left, Right uint64
				Panic                                   bool
			}{ids[0], ids[1], v[0], v[1], v[2], result, x.Balance, y.Balance, panicked}
			raw, err := json.Marshal(row)
			if err != nil {
				t.Fatal(err)
			}
			fmt.Printf("transfer/%d %s\n", strconv.IntSize, raw)
		}
	}
}
