package bank

import (
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"testing"
)

type row struct {
	Name  string
	In    []int64
	Out   []int64 // err != nil is 0 or 1.
	Panic bool
}

func failed(err error) int64 {
	if err != nil {
		return 1
	}
	return 0
}

// TestNativeWrapping prints compiled Go observations for the differential test
// in internal/core.
func TestNativeWrapping(t *testing.T) {
	show := func(name string, call func() []int64, in ...int64) {
		r := row{Name: name, In: in}
		func() {
			defer func() { r.Panic = recover() != nil }()
			r.Out = call()
		}()
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("wrapping/%d %s\n", strconv.IntSize, data)
	}
	for _, balance := range []int64{math.MinInt64, -1, 0, 7, math.MaxInt64} {
		for _, state := range []State{Open, Closed, -1} {
			show("Account.Audit", func() []int64 { return []int64{failed(Account{balance, state}.Audit())} }, balance, int64(state))
			for _, n := range []int64{math.MinInt64, 0, 1, 7, 8, math.MaxInt64} {
				a := Account{balance, state}
				show("Account.Withdraw", func() []int64 {
					err := a.Withdraw(n)
					return []int64{failed(err), a.Balance, int64(a.State)}
				}, balance, int64(state), n)
			}
		}
	}
	for _, p := range []int{math.MinInt, -1, 0, 1, 80, 65535, 65536, math.MaxInt} {
		show("ParsePort", func() []int64 { port, err := ParsePort(p); return []int64{int64(port), failed(err)} }, int64(p))
		show("Wrap", func() []int64 { return []int64{failed(Wrap(p))} }, int64(p))
		show("Eof", func() []int64 { return []int64{failed(Eof(p))} }, int64(p))
	}
	for _, total := range []int64{math.MinInt64, -1, 0, 1} {
		for _, n := range []int64{-1, 0, 2} {
			show("Share", func() []int64 { return []int64{failed(Share(total, n))} }, total, n)
		}
	}
	for _, in := range [][2]uint8{{0, 0}, {5, 0}, {5, 6}, {5, 5}, {5, 1}, {9, 4}} {
		show("Drain", func() []int64 { n, err := Drain(in[0], in[1]); return []int64{int64(n), failed(err)} }, int64(in[0]), int64(in[1]))
	}
}

// TestFormattingRunsCode shows what the rejected probes guard against:
// building an error can change a variable, and an error variable can be nil.
func TestFormattingRunsCode(t *testing.T) {
	for name, call := range map[string]func() error{
		"Error":  func() error { return Counts(1) },
		"Format": func() error { return Formats(1) },
		"other":  Other,
	} {
		before := formatted
		if call() == nil || formatted == before {
			t.Errorf("%s: the formatting method did not run", name)
		}
	}
	Clear()
	box[int]{}.clear()
	*address() = nil
	for name, read := range map[string]func() error{
		"cleared": ReadCleared, "generic": ReadGeneric, "address": ReadAddress, "init": ReadInit, "never": ReadNever,
	} {
		if err := read(); err != nil {
			t.Errorf("%s: got %v, want nil", name, err)
		}
	}
}
