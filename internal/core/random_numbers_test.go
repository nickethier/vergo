package core_test

import (
	"errors"
	"fmt"
	"math"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/random"
)

const randomFixture = "./testdata/random"

// limited wraps a function of the fixture that gets a limit, for limits that fit
// its type.
func limited[T int | int32 | int64 | uint | uint8 | uint32 | uint64 | random.Level](f func(T) T) func(uint64) (uint64, bool) {
	return func(n uint64) (out uint64, panics bool) {
		defer func() { panics = recover() != nil }()
		return uint64(f(T(n))), false
	}
}

func randomValue(typ string, x uint64) core.Value {
	switch typ {
	case "int8":
		return core.Value{Word: uint64(int8(x))}
	case "int32":
		return core.Value{Word: uint64(int32(x))}
	case "uint8":
		return core.Value{Word: uint64(uint8(x))}
	case "uint32", "float32":
		return core.Value{Word: uint64(uint32(x))}
	}
	return core.Value{Word: x}
}

// Go returns only numbers in the documented range and panics as documented. The
// model does the same for any number from outside, and gives each number that
// Go returned if the number from outside is the same.
func TestRandomNumbers(t *testing.T) {
	limits := []uint64{0, 1, 2, 3, 7, 100, math.MaxInt8, math.MaxInt32, math.MaxInt64, 1 << 63, math.MaxUint64, math.MaxUint64 - 1}
	outside := append([]uint64{5, 1 << 20, 1 << 31, 1 << 62, 1<<63 + 5}, limits...)
	for name, run := range map[string]func(uint64) (uint64, bool){
		"IntN": limited(random.IntN), "Int32N": limited(random.Int32N), "Int64N": limited(random.Int64N), "UintN": limited(random.UintN),
		"Uint32N": limited(random.Uint32N), "Uint64N": limited(random.Uint64N), "NLevel": limited(random.NLevel), "NByte": limited(random.NByte),
		"NDuration": limited(func(n int64) int64 { return int64(random.NDuration(time.Duration(n))) }),
		"OldIntn":   limited(random.OldIntn), "OldInt31n": limited(random.OldInt31n), "OldInt63n": limited(random.OldInt63n),
	} {
		p := evalLoad(t, ".", randomFixture, name)
		typ := p.Inputs[0]
		signed := !strings.HasPrefix(typ, "u")
		eval := func(limit, answer uint64) (uint64, bool) {
			got, err := core.EvalAnswers(p, []core.Value{randomValue(typ, limit)}, 1, func(core.Answer) core.Value { return randomValue(typ, answer) })
			if err != nil && !errors.Is(err, core.ErrPanic) {
				t.Fatalf("%s(%d): %v", name, int64(limit), err)
			}
			if err != nil {
				return 0, true
			}
			return got[0].Word, false
		}
		below := func(limit, x uint64) bool {
			n := randomValue(typ, limit).Word
			return x < n && (!signed || int64(x) >= 0)
		}
		for _, limit := range limits {
			for range 200 {
				want, panics := run(limit)
				if n := randomValue(typ, limit).Word; panics != (n == 0 || signed && int64(n) < 0) || !panics && !below(limit, want) {
					t.Fatalf("Go: %s(%d) = %d, %t", name, int64(limit), int64(want), panics)
				}
				if got, failed := eval(limit, want); failed != panics || !panics && got != want {
					t.Fatalf("%s(%d) = %d, %t, want %d, %t", name, int64(limit), int64(got), failed, int64(want), panics)
				}
				if panics {
					break
				}
			}
			for _, x := range outside {
				if got, failed := eval(limit, x); !failed && !below(limit, got) {
					t.Errorf("%s(%d) = %d for %d from outside", name, int64(limit), int64(got), int64(x))
				}
			}
		}
	}
}

func TestRandomNumbersWithoutLimit(t *testing.T) {
	bits32 := func(f func() float32) func() uint64 { return func() uint64 { return uint64(math.Float32bits(f())) } }
	bits64 := func(f func() float64) func() uint64 { return func() uint64 { return math.Float64bits(f()) } }
	number := func(f func() int) func() uint64 { return func() uint64 { return uint64(f()) } }
	for name, run := range map[string]func() uint64{
		"Int": number(random.Int), "OldInt": number(random.OldInt), "Float64": bits64(random.Float64), "OldFloat64": bits64(random.OldFloat64), "Float32": bits32(random.Float32), "OldFloat32": bits32(random.OldFloat32),
	} {
		p := evalLoad(t, ".", randomFixture, name)
		typ := p.Results[0]
		in := func(x uint64) bool {
			switch typ {
			case "float32":
				f := math.Float32frombits(uint32(x))
				return 0 <= f && f < 1
			case "float64":
				f := math.Float64frombits(x)
				return 0 <= f && f < 1
			}
			return int64(x) >= 0
		}
		eval := func(answer uint64) uint64 {
			got, err := core.EvalAnswers(p, nil, 1, func(core.Answer) core.Value { return randomValue(typ, answer) })
			if err != nil {
				t.Fatalf("%s: %v", name, err)
			}
			return got[0].Word
		}
		for range 1000 {
			want := run()
			if got := eval(want); !in(want) || got != want {
				t.Fatalf("%s: got %#x, want %#x", name, got, want)
			}
		}
		for _, x := range []uint64{0, 1, math.MaxInt64, 1 << 63, math.MaxUint64, math.Float64bits(1), math.Float64bits(-1), math.Float64bits(math.NaN()), math.Float64bits(math.Inf(1)), math.Float64bits(math.Nextafter(1, 0)), uint64(math.Float32bits(1)), uint64(math.Float32bits(-1)), uint64(math.Float32bits(float32(math.NaN()))), uint64(math.Float32bits(math.Nextafter32(1, 0)))} {
			if got := eval(x); !in(got) {
				t.Errorf("%s: %#x for %#x from outside", name, got, x)
			}
		}
	}
}

// Each call asks for a number of its own, also in a loop and in a function that
// runs twice.
func TestRandomCalls(t *testing.T) {
	for name, tc := range map[string]struct {
		input uint64
		calls int
		want  uint64
	}{"Dice": {3, 3, 123}, "Pair": {50, 2, 1}, "Jitter": {40, 1, 20}} {
		p := evalLoad(t, ".", randomFixture, name)
		keys := map[string]int{}
		got, err := core.EvalAnswers(p, []core.Value{{Word: tc.input}}, 1<<10, func(a core.Answer) core.Value {
			key := fmt.Sprint(a.Key)
			if _, ok := keys[key]; !ok {
				keys[key] = len(keys)
			}
			return core.Value{Word: uint64(keys[key])}
		})
		if err != nil || len(keys) != tc.calls || got[0].Word != tc.want {
			t.Errorf("%s: %v %v with %d keys, want %d with %d", name, got, err, len(keys), tc.want, tc.calls)
		}
		text := core.ModelAssumptions([]*core.Program{p})
		if text[core.RandomNumbersKey] != core.RandomNumbersAssumption || text[core.UnknownCallsKey] != "" {
			t.Errorf("%s: assumptions %v", name, text)
		}
		if err := core.OnlyForRules([]*core.Program{p}); err == nil || !strings.Contains(err.Error(), "math/rand/v2.") {
			t.Errorf("%s: a contract can use it: %v", name, err)
		}
		_, shape, err := core.RenderWithInterface(p, "auto")
		if err != nil {
			t.Fatal(err)
		}
		recorded := map[string]string{}
		for key, value := range text {
			recorded[key] = value
		}
		if err := core.CheckBoundaryAssumptions([]core.RenderInterface{shape}, recorded); err != nil {
			t.Errorf("%s: %v", name, err)
		}
		delete(recorded, core.RandomNumbersKey)
		if err := core.CheckBoundaryAssumptions([]core.RenderInterface{shape}, recorded); err == nil {
			t.Errorf("%s: a report without the assumption is accepted", name)
		}
		var report core.RuleAssumptions
		report.Add("random."+name, []string{core.RandomNumbersAssumption}, nil)
		if got := report.Full(); !reflect.DeepEqual(got, []string{core.RandomNumbersAssumption}) {
			t.Errorf("report: %q", got)
		}
	}
	if text := core.ModelAssumptions([]*core.Program{loadUnknown(t, "Twice")}); text[core.RandomNumbersKey] != "" {
		t.Errorf("Twice: %q", text[core.RandomNumbersKey])
	}
}

// A generator can have a seed that the code knows, and Shuffle runs code of the
// caller.
func TestRandomRejections(t *testing.T) {
	for _, name := range []string{"Generator", "Seeded", "OldSeeded", "Seed", "Perm", "Shuffle"} {
		if p, err := core.Load(".", randomFixture, name); err == nil {
			t.Errorf("%s is accepted, with calls %v", name, p.UnknownCalls())
		}
	}
}
