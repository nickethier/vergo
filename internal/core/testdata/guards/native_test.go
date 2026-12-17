package guards

import (
	"encoding/json"
	"fmt"
	"strconv"
	"testing"
)

func TestNativeGuards(t *testing.T) {
	type observation struct {
		Input, Post []uint64
		X, Result   int
	}
	rows := map[string][]observation{}
	minInt := -MaxInt - 1
	for name, scan := range map[string]func([]uint64) int{
		"E":            E,
		"LenFirst":     LenFirst,
		"LenFirstBool": func(s []uint64) int { return LenFirstBool(s, false) },
		"Divide":       Divide,
	} {
		for _, s := range [][]uint64{nil, {3}, {9}, {^uint64(0)}} {
			rows[name] = append(rows[name], observation{Input: s, Result: scan(s)})
		}
	}
	if rows["E"][1].Result != 0 || rows["E"][2].Result != minInt {
		t.Fatal("scan result")
	}
	for name, write := range map[string]func([]uint64, int){
		"W":            W,
		"B":            func(s []uint64, x int) { B(s, x, false) },
		"QuotientBool": func(s []uint64, x int) { QuotientBool(s, x, false) },
		"AddLeft":      AddLeft,
		"Product":      Product,
		"Quotient":     Quotient,
		"Shift":        Shift,
	} {
		for _, x := range []int{MaxInt, minInt} {
			for _, s := range [][]uint64{nil, {9}} {
				input := append([]uint64(nil), s...)
				write(s, x)
				rows[name] = append(rows[name], observation{Input: input, X: x, Post: s})
			}
		}
	}
	if rows["W"][1].Post[0] != uint64(minInt) || rows["B"][1].Post[0] != uint64(minInt) {
		t.Fatal("converted minimum")
	}
	data, err := json.Marshal(rows)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("guards/%d: %s\n", strconv.IntSize, data)
}
