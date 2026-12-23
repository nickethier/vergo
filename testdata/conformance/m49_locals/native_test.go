package locals

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

// row is one compiled call. An account lists its fields in order, and an owner
// as its bytes. Integers are in two's complement.
type row struct {
	Name     string
	Accounts [][][]uint64
	Args     []uint64
	Out      []uint64
	Panic    bool
}

func (a Account) state() [][]uint64 {
	owner := []uint64{}
	for _, b := range []byte(a.owner) {
		owner = append(owner, uint64(b))
	}
	return [][]uint64{{uint64(a.balance)}, {uint64(a.used[0]), uint64(a.used[1])}, owner}
}

func flag(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func show(t *testing.T, name string, accounts []Account, args []int64, call func() []uint64) {
	out := row{Name: name, Accounts: [][][]uint64{}}
	for _, a := range accounts {
		out.Accounts = append(out.Accounts, a.state())
	}
	for _, x := range args {
		out.Args = append(out.Args, uint64(x))
	}
	func() {
		defer func() { out.Panic = recover() != nil }()
		out.Out = call()
	}()
	data, err := json.Marshal(out)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("locals/%d %s\n", strconv.IntSize, data)
}

func pair(a, b int64) []uint64 { return []uint64{uint64(a), uint64(b)} }

// TestNativeLocals prints compiled Go observations for the differential test
// in internal/core.
func TestNativeLocals(t *testing.T) {
	amounts := []int64{math.MinInt64, -1, 0, 1, 3, 10, 11, math.MaxInt64}
	for _, balance := range []int64{-5, 0, 10, math.MaxInt64} {
		for _, n := range amounts {
			show(t, "Ordered", nil, []int64{balance, n}, func() []uint64 { return []uint64{flag(Ordered(balance, n))} })
			for _, m := range []int64{0, 7, 10} {
				show(t, "Spend", nil, []int64{balance, n, m}, func() []uint64 {
					left, ok := Spend(balance, n, m)
					return []uint64{uint64(left), flag(ok)}
				})
			}
		}
	}
	accounts := []Account{
		{balance: 10, owner: "a"},
		{balance: math.MaxInt64 - 2, used: [2]uint16{65535, 65534}, owner: "é"},
		{balance: -4, used: [2]uint16{7, 65535}},
	}
	for _, a := range accounts {
		for _, n := range amounts {
			show(t, "Copy", []Account{a}, []int64{n}, func() []uint64 { return pair(Copy(a, n)) })
			for _, fee := range []int64{-1, 0, 7} {
				show(t, "Settle", []Account{a}, []int64{n, fee}, func() []uint64 { return []uint64{uint64(Settle(a, n, fee))} })
			}
			for _, b := range accounts {
				show(t, "Move", []Account{a, b}, []int64{n}, func() []uint64 { return pair(Move(a, b, n)) })
			}
		}
		for _, slot := range []int64{-1, 0, 1, 2} {
			show(t, "Slot", []Account{a}, []int64{slot}, func() []uint64 { return []uint64{uint64(Slot(a, int(slot)))} })
		}
	}
	for _, n := range []int64{-1, 40, 99, 100} {
		show(t, "Through", nil, []int64{n}, func() []uint64 { return []uint64{uint64(Through(n))} })
	}
}

// TestUnordered shows why the model rejects Unordered. Go may read the field
// before or after the call, and the gc compiler reads it after.
func TestUnordered(t *testing.T) {
	left, ok := Unordered(Account{balance: 5}, 2)
	if !ok || left != 3 && left != 5 {
		t.Fatalf("unexpected result: %d %t", left, ok)
	}
}
