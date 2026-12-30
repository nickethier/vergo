package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const mapRangeFixture = "../../testdata/conformance/m78_map_range"

// Compare compiled loops over maps with the model, which gets the entries in
// the order that Go used if the result shows it.
func TestMapRange(t *testing.T) {
	compareNative(t, mapRangeFixture, "TestNativeVisits", "visits", map[string]shape{
		"Total": {7, true}, "Max": {4, true}, "AllPositive": {5, true}, "Empty": {4, false}, "Set.Names": {15, true}, "Set.Weight": {15, true},
		"Some": {35, true}, "SameKeys": {15, true}, "Smallest": {10, true}, "Unknown": {12, true}, "Mean": {5, true},
		"Either": {14, true}, "None": {1, true},
	})
}

// A run that could see two orders of one map, or the order of a list that the
// function made, stays unsupported.
func TestMapRangeRejections(t *testing.T) {
	const twice, other = "range over more than once", "not a parameter of the function"
	for name, want := range map[string]string{
		"TwoCalls": twice, "TwoLoops": twice, "LoopThenCall": twice,
		"LocalFirst": other, "Chosen": other,
		"Drop":           "expected a local or nil map",
		"Settings.Total": other,
	} {
		if _, err := core.Load(mapRangeFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got %v", name, err)
		}
	}
}

// The order of these loops makes no difference, see any_order.go.
func TestMapRangeAnyOrder(t *testing.T) {
	entry := func(k byte, n uint64) core.Value {
		return core.Value{Fields: []core.Value{{Slice: []uint64{uint64(k)}}, {Word: n}}}
	}
	m := core.Value{Fields: []core.Value{entry('b', 2), entry('a', 5)}}
	for name, c := range map[string]struct {
		args []core.Value
		want uint64
	}{
		"Repeated": {[]core.Value{m, {Word: 3}}, 21}, "Nested": {[]core.Value{m}, 4}, "TwoArguments": {[]core.Value{m}, 1}, "Local": {[]core.Value{{Word: 4}}, 5},
	} {
		p := evalLoad(t, mapRangeFixture, ".", name)
		checkEval(t, p, c.args, nil, c.want)
		// Only the outer loop of Nested goes over the entries themselves.
		if got := core.ModelAssumptions([]*core.Program{p})[core.MapRangeAssumptionKey] != ""; got != (name == "Nested") {
			t.Errorf("%s: assumption about the order: %v", name, got)
		}
	}
}

func TestMapRangeAssumption(t *testing.T) {
	for name, want := range map[string]bool{"Total": true, "Empty": true, "Mean": true, "SameKeys": true} {
		p := evalLoad(t, mapRangeFixture, ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			if got := core.ModelAssumptions([]*core.Program{p})[core.MapRangeAssumptionKey] != ""; got != want {
				t.Errorf("%s: got %v", name, got)
			}
		}
	}
}

// Validate accepts a visit only of an input that the loader has checked.
func TestMapRangeValidation(t *testing.T) {
	for name, change := range map[string]func(p *core.Program, e *core.Expr){
		"unchecked":     func(p *core.Program, _ *core.Expr) { p.MapVisits = nil },
		"another input": func(p *core.Program, _ *core.Expr) { p.MapVisits = []int{1} },
		"result type":   func(_ *core.Program, e *core.Expr) { e.Type = "int" },
		"position type": func(_ *core.Program, e *core.Expr) { e.Args[1] = &core.Expr{Op: "const", Type: "bool", Value: "true"} },
		"no position":   func(_ *core.Program, e *core.Expr) { e.Args = e.Args[:1] },
		"no map":        func(_ *core.Program, e *core.Expr) { e.Args[0] = nil },
		"not a map":     func(_ *core.Program, e *core.Expr) { e.Args[0] = e.Args[1] },
	} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, mapRangeFixture, ".", "Set.Names")
			e := findOp(reflect.ValueOf(p), "map-key")
			if e == nil || core.Validate(p) != nil {
				t.Fatal("no valid visit")
			}
			change(p, e)
			if core.Validate(p) == nil {
				t.Error("accepted")
			}
		})
	}
}
