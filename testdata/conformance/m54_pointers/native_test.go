package pointers

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

// row is one compiled call. Before and After hold one account for each pointer,
// with its fields in order and then the bytes of its owner. A nil pointer keeps the account it was given in the
// model, and two equal IDs mean one account. Integers are in two's complement.
type row struct {
	Name          string
	IDs           []uint64
	Before, After [][]uint64
	Args, Out     []uint64
	Text          []uint64
	Panic         bool
}

func (a Account) state() []uint64 {
	return append([]uint64{uint64(a.balance), uint64(a.limits.low), uint64(a.limits.high), uint64(a.takes), flag(a.closed)}, letters(a.owner)...)
}

func letters(s string) []uint64 {
	out := []uint64{}
	for _, b := range []byte(s) {
		out = append(out, uint64(b))
	}
	return out
}

func flag(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func show(t *testing.T, name string, text string, ids []uint64, accounts []Account, args []int64, call func(p []*Account) []uint64) {
	out := row{Name: name, IDs: ids, Text: letters(text)}
	pointers := make([]*Account, len(ids))
	for i, id := range ids {
		out.Before = append(out.Before, accounts[i].state())
		if id == 0 {
			continue
		}
		for j := range i {
			if ids[j] == id {
				pointers[i] = pointers[j]
			}
		}
		if pointers[i] == nil {
			a := accounts[i]
			pointers[i] = &a
		}
	}
	for _, x := range args {
		out.Args = append(out.Args, uint64(x))
	}
	func() {
		defer func() { out.Panic = recover() != nil }()
		out.Out = call(pointers)
	}()
	for i, p := range pointers {
		if p == nil {
			p = &accounts[i]
		}
		out.After = append(out.After, p.state())
	}
	data, err := json.Marshal(out)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("pointers/%d %s\n", strconv.IntSize, data)
}

// TestNativePointers prints compiled Go observations for the differential test
// in internal/core.
func TestNativePointers(t *testing.T) {
	accounts := []Account{
		{balance: 10, takes: 255, owner: "é"},
		{balance: math.MaxInt64 - 1, limits: Limits{low: 3, high: 9}},
		{balance: -4, closed: true, owner: "b"},
	}
	amounts := []int64{math.MinInt64, -1, 0, 1, 7, 10, math.MaxInt64}
	for i := range accounts {
		one := accounts[i:]
		for _, id := range []uint64{0, 5} {
			ids := []uint64{id}
			for _, n := range amounts {
				args := []int64{n}
				show(t, "Checked", "", ids, one, args, func(p []*Account) []uint64 { return []uint64{flag(Checked(p[0], n))} })
				show(t, "Fresh", "", ids, one, args, func(p []*Account) []uint64 { return []uint64{flag(Fresh(p[0], n))} })
				show(t, "Ratio", "", ids, one, args, func(p []*Account) []uint64 { return []uint64{uint64(Ratio(p[0], n))} })
				show(t, "Undo", "", ids, one, args, func(p []*Account) []uint64 { return []uint64{uint64(Undo(p[0], n))} })
				show(t, "Value", "", ids, one, args, func(p []*Account) []uint64 { return []uint64{uint64(Value(p[0], n))} })
			}
		}
	}
	for _, ids := range [][]uint64{{0, 0}, {0, 2}, {1, 0}, {1, 2}, {3, 3}} {
		for i := range 2 {
			for _, n := range amounts {
				args := []int64{n}
				show(t, "Late", "", ids, accounts[i:], args, func(p []*Account) []uint64 { return []uint64{uint64(Late(p[0], p[1], n))} })
				show(t, "Move", "", ids, accounts[i:], args, func(p []*Account) []uint64 {
					ok, x := Move(p[0], p[1], n)
					return []uint64{flag(ok), uint64(x)}
				})
			}
			for _, owner := range []string{"", "b", "é"} {
				show(t, "Hand", owner, ids, accounts[i:], nil, func(p []*Account) []uint64 {
					x, y := Hand(p[0], p[1], owner)
					return []uint64{flag(x), flag(y)}
				})
			}
		}
	}
	for a := range uint64(4) {
		for b := range uint64(4) {
			for c := range uint64(4) {
				show(t, "Three", "", []uint64{a, b, c}, accounts, nil, func(p []*Account) []uint64 { return []uint64{uint64(Three(p[0], p[1], p[2]))} })
			}
		}
	}
}

// TestUnordered shows why the model rejects Unordered. With one account behind
// both pointers, Go may read the field before or after the call.
func TestUnordered(t *testing.T) {
	a := &Account{balance: 5}
	if x := Unordered(a, a); x != 5 && x != 6 {
		t.Fatalf("unexpected result %d", x)
	}
}
