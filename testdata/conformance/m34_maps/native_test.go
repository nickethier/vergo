package counts

import (
	"encoding/json"
	"fmt"
	"strconv"
	"testing"
)

func TestNativeMaps(t *testing.T) {
	type row struct {
		Name           string
		A, B           []byte
		X, Y           int
		Flag           bool
		Value          int
		Present, Panic bool
	}
	observe := func(r row) {
		defer func() {
			r.Panic = recover() != nil
			data, err := json.Marshal(r)
			if err != nil {
				t.Fatal(err)
			}
			fmt.Printf("maps/%d %s\n", strconv.IntSize, data)
		}()
		switch r.Name {
		case "Count":
			r.Value = int(Count(r.A, byte(r.X)))
		case "Tags":
			r.Value = int(Tags(string(r.A), uint8(r.X)))
		case "Words":
			v, ok := Words(string(r.A), string(r.B), uint8(r.X))
			r.Value, r.Present = int(v), ok
		case "Remove":
			v, ok := Remove(r.X, r.Y, r.Flag)
			r.Value, r.Present = int(v), ok
		case "Nil":
			v, ok := Nil(string(r.A), r.Flag)
			r.Value, r.Present = int(v), ok
		}
	}
	for _, a := range [][]byte{nil, {0}, {255}, {0, 255, 0, 255}, {0xef, 0xbf, 0xbd}} {
		for _, x := range []int{0, 255} {
			observe(row{Name: "Count", A: a, X: x})
		}
		for _, n := range []int{0, 3} {
			observe(row{Name: "Tags", A: a, X: n})
		}
		for _, b := range [][]byte{a, {255}} {
			observe(row{Name: "Words", A: a, B: b, X: 255})
		}
		for _, write := range []bool{false, true} {
			observe(row{Name: "Nil", A: a, Flag: write})
		}
	}
	for _, x := range []int{-1, 0, 1 << (strconv.IntSize - 2)} {
		for _, y := range []int{x, 0} {
			for _, reset := range []bool{false, true} {
				observe(row{Name: "Remove", X: x, Y: y, Flag: reset})
			}
		}
	}
}
