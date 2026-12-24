package fresh

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

// row is one compiled call. A struct in Out lists its fields, and an owner is a
// list of bytes. Integers are in two's complement.
type row struct {
	Name  string
	Args  []uint64
	Out   []any
	Panic bool
}

func (a *Account) state() [][]uint64 {
	owner := []uint64{}
	for _, b := range []byte(a.owner) {
		owner = append(owner, uint64(b))
	}
	return [][]uint64{{uint64(a.balance)}, {uint64(a.used[0]), uint64(a.used[1])}, owner}
}

func show(t *testing.T, name string, args []uint64, call func() []any) {
	out := row{Name: name, Args: args}
	func() {
		defer func() { out.Panic = recover() != nil }()
		out.Out = call()
	}()
	data, err := json.Marshal(out)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("fresh/%d %s\n", strconv.IntSize, data)
}

func number(n int64) []uint64 { return []uint64{uint64(n)} }

func flag(b bool) []uint64 {
	if b {
		return []uint64{1}
	}
	return []uint64{0}
}

// TestNativeNew prints compiled Go observations for the differential test in
// internal/core.
func TestNativeNew(t *testing.T) {
	balances := []int64{math.MinInt64, -1, 0, 1, 10, math.MaxInt64}
	for _, balance := range balances {
		args := number(balance)
		show(t, "New", args, func() []any { return []any{New(balance).state()} })
		for _, slot := range []int{-1, 0, 1, 2} {
			show(t, "Open", []uint64{uint64(balance), uint64(slot)}, func() []any { return []any{Open(balance, slot).state()} })
		}
		for _, n := range []int64{math.MinInt64, -1, 0, 1, 10, 11, math.MaxInt64} {
			args := []uint64{uint64(balance), uint64(n)}
			show(t, "Spend", args, func() []any { return []any{flag(Spend(balance, n))} })
			for name, split := range map[string]func(int64, int64) (*Account, *Account, bool){"Split": Split, "Forward": Forward} {
				show(t, name, args, func() []any {
					a, b, ok := split(balance, n)
					return []any{a.state(), b.state(), flag(ok)}
				})
			}
			for name, pair := range map[string]func(int64, int64) (int64, int64){"Apart": Apart, "Copied": Copied} {
				show(t, name, args, func() []any {
					a, b := pair(balance, n)
					return []any{number(a), number(b)}
				})
			}
		}
	}
	for _, data := range [][]uint64{{}, {3}, {math.MaxUint64, 1}} {
		show(t, "First", data, func() []any { return []any{[]uint64{First(data)}} })
		show(t, "Wrap", data, func() []any {
			b := Wrap(data)
			return []any{[][]uint64{b.data, {uint64(b.n)}}}
		})
	}
}

// TestShared shows why a new struct cannot be returned twice or kept.
func TestShared(t *testing.T) {
	a, b := Twice(5)
	a.balance = 1
	if b.balance != 1 {
		t.Fatal("expected one account behind both results")
	}
	a = Kept(5)
	kept.balance = 1
	if a.balance != 1 {
		t.Fatal("expected the kept account to change")
	}
}
