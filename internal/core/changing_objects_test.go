package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/changing"
)

// Compare compiled Go, the evaluator and both Lean definitions for objects that
// their methods change.
func TestChangingObjects(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	compareFunctions(t, "./testdata/changing", map[string]any{
		"Stored": changing.Stored, "Counted": changing.Counted, "Nil": changing.Nil, "Nilness": changing.Nilness, "Named": changing.Named,
		"Distinct": changing.Distinct, "Nested": changing.Nested, "Replaced": changing.Replaced, "Locked": changing.Locked,
		"Totalled": changing.Totalled, "Ordered": changing.Ordered, "Last": changing.Last, "First": changing.First,
	}, func(typ reflect.Type) any {
		if typ == reflect.TypeFor[uint8]() {
			return []uint8{0, 1, 2, 3, 4}
		}
		return []int{-1, 1, 3}
	})
}

const changingFixture = "../../testdata/conformance/m106_changing"

// In each of these, a map has two names, or a lock can be taken twice, stay
// taken or be given back too often.
func TestChangingObjectBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	const (
		second = "may have a second name while the code writes to it"
		same   = "which may be the same map, and the code writes to one"
		local  = "expected a local or nil map"
		nested = "a call while a lock is held, which takes, copies or replaces a lock"
	)
	for name, want := range map[string]string{
		"Shared": second, "Given": local, "Copied": second, "ByValue": second, "Cache.Value": second, "Kept": second,
		"After": second, "InBoth": second, "Pair.Both": same, "Pair.Swap": same, "Captured": second, "Global": second, "Old": second,
		"BesideCall": "does not order a map read against a call",
		"Unordered":  local, "Ranged": "range over a map", "InSlice": "not modeled", "Phi": second,
		"Counter.Twice": nested, "Counter.InCall": nested, "Counter.Stays": "returns while it holds a lock", "Counter.NotHeld": "may not hold",
		"Counter.Move": "may hold the same one", "Counter.Copy": "copied or replaced while its lock is held",
	} {
		if _, err := core.Load(changingFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// The report says which of these models a function uses.
func TestChangingObjectAssumptions(t *testing.T) {
	for name, want := range map[string][2]bool{
		"Cache.Put": {true, true}, "Cache.Inc": {true, true}, "Cache.Drop": {true, false}, "Counter.Add": {false, true}, "Order.Add": {false, false},
	} {
		p := evalLoad(t, ".", "./testdata/changing", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			text := core.ModelAssumptions([]*core.Program{p})
			if got := [2]bool{text[core.HeldMapsAssumptionKey] != "", text[core.FreeLocksAssumptionKey] != ""}; got != want {
				t.Errorf("%s: got %v, want %v", name, got, want)
			}
		}
	}
}
