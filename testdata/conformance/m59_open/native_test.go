package open

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

// row is one compiled call. A struct in Out lists its fields, and an owner is a
// list of bytes. Integers are in two's complement. A nil pointer is written as
// a zero struct, which is what the model returns for it.
type row struct {
	Name  string
	Args  []int64
	Out   []any
	Panic bool
}

func state(a *Account) [][]uint64 {
	if a == nil {
		a = new(Account)
	}
	owner := []uint64{}
	for _, b := range []byte(a.owner) {
		owner = append(owner, uint64(b))
	}
	return [][]uint64{{uint64(a.balance)}, owner}
}

func number(n int64) []uint64 { return []uint64{uint64(n)} }

func flag(b bool) []uint64 {
	if b {
		return []uint64{1}
	}
	return []uint64{0}
}

func show(t *testing.T, name string, args []int64, call func() []any) {
	out := row{Name: name, Args: args}
	func() {
		defer func() { out.Panic = recover() != nil }()
		out.Out = call()
	}()
	data, err := json.Marshal(out)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("open/%d %s\n", strconv.IntSize, data)
}

// TestNativeOpen prints compiled Go observations for the differential test in
// internal/core.
func TestNativeOpen(t *testing.T) {
	// A pointer is nil only with an error.
	pair := func(a *Account, err error) []any {
		if a == nil && err == nil {
			t.Fatal("nil without an error")
		}
		return []any{state(a), flag(err != nil)}
	}
	balances := []int64{math.MinInt64, -1, 0, 1, 7, 1000, 1001, math.MaxInt64}
	for _, x := range balances {
		one := []int64{x}
		show(t, "Open", one, func() []any { return pair(Open(x)) })
		show(t, "Forward", one, func() []any { return pair(Forward(x)) })
		show(t, "Must", one, func() []any { return []any{state(Must(x))} })
		show(t, "Swapped", one, func() []any { return []any{number(Swapped(x))} })
		show(t, "Works", one, func() []any { return []any{flag(Works(x))} })
		show(t, "Late", one, func() []any {
			a, b, err := Late(x)
			return []any{state(a), state(b), flag(err != nil)}
		})
		for _, n := range []int64{math.MinInt64, 0, 1, 7, 8, math.MaxInt64} {
			two := []int64{x, n}
			show(t, "Spend", two, func() []any { return []any{flag(Spend(x, n))} })
			show(t, "Reserve", two, func() []any { return pair(Reserve(x, n)) })
			for _, to := range []int64{-1, 0, 999, 1001} {
				show(t, "Pay", []int64{x, to, n}, func() []any {
					a, b := Pay(x, to, n)
					return []any{number(a), number(b)}
				})
			}
		}
	}
}

// TestNil shows why a caller has to look at the error first.
func TestNil(t *testing.T) {
	defer func() {
		if recover() == nil {
			t.Fatal("expected a nil dereference")
		}
	}()
	Unchecked(-1)
}
