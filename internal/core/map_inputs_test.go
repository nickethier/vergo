package core_test

import (
	"encoding/hex"
	"encoding/json"
	"fmt"
	"maps"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const mapInputsFixture = "../../testdata/conformance/m66_maps"

type shape struct {
	count int
	loop  bool
}

// Compare compiled functions that read maps from their caller with fresh and
// restored IR and both Lean definitions.
func TestMapInputs(t *testing.T) {
	compareNative(t, mapInputsFixture, "TestNativeMaps", "maps", map[string]shape{
		"FromEnv": {12, false}, "Get": {36, false}, "Seats": {16, false}, "Set.Has": {16, false},
		"Can": {32, false}, "Flag": {6, false}, "Size": {4, false}, "Either": {72, false}, "Pick": {72, false},
		"All": {10, true}, "Set.Known": {9, true}, "Largest": {9, true}, "Resolve": {16, true}, "Defaults": {12, false}, "None": {1, false}, "Team": {4, false},
		"Params.ByName": {6, true},
	})
}

// compareNative runs a native test that prints one row for each call and
// compares every row with the model.
func compareNative(t *testing.T, fixture, test, prefix string, shapes map[string]shape) {
	t.Helper()
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name    string
		In, Out []any
		Fuel    int
	}
	// observed turns one observation into an evaluator value and a Lean term.
	var observed func(x any) (core.Value, string)
	observed = func(x any) (core.Value, string) {
		if list, ok := x.(map[string]any); ok {
			items, ok := list["List"].([]any)
			if entries, isMap := list["Map"].([]any); isMap {
				if items = entries; len(entries) != 0 {
					// A later entry with the same key must not count.
					first, last := entries[0].([]any), entries[len(entries)-1].([]any)
					items = append(slices.Clone(entries), []any{first[0], last[1]})
				}
			} else if !ok {
				t.Fatalf("unknown input %v", x)
			}
			v, term := observed(items)
			if text, ok := firstText(items); ok && text != "true" && text != "false" && text[0] != 'x' {
				for _, f := range v.Fields { // The evaluator keeps numbers as words.
					v.Slice = append(v.Slice, f.Word)
				}
				v.Fields = nil
			}
			return v, "[" + strings.TrimSuffix(strings.TrimPrefix(term, "⟨"), "⟩") + "]"
		}
		if fields, ok := x.([]any); ok {
			v, terms := core.Value{}, []string{}
			for _, f := range fields {
				value, term := observed(f)
				v.Fields, terms = append(v.Fields, value), append(terms, term)
			}
			return v, "⟨" + strings.Join(terms, ",") + "⟩"
		}
		s := x.(string)
		if text, ok := strings.CutPrefix(s, "x"); ok {
			data, err := hex.DecodeString(text)
			if err != nil {
				t.Fatal(err)
			}
			v, cells := core.Value{Slice: []uint64{}}, []string{}
			for _, b := range data {
				v.Slice, cells = append(v.Slice, uint64(b)), append(cells, fmt.Sprint(b))
			}
			return v, "[" + strings.Join(cells, ",") + "]"
		}
		if s == "true" || s == "false" {
			v := core.Value{}
			if s == "true" {
				v.Word = 1
			}
			return v, s
		}
		n, err := strconv.ParseInt(s, 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		return core.Value{Word: uint64(n)}, "(" + s + ")"
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, fixture, test)), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("%s/%d ", prefix, bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, fixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count || p.Bits != bits {
						t.Fatalf("%d bits, %d observations", p.Bits, len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						var args, want []core.Value
						var input string
						for _, x := range r.In {
							v, term := observed(x)
							args, input = append(args, v), input+" "+term
						}
						terms := []string{}
						for _, x := range r.Out {
							v, term := observed(x)
							want, terms = append(want, v), append(terms, term)
						}
						status, output := core.Returned, "("+strings.Join(terms, ",")+")"
						if shape.loop {
							// The outcome of a function that can panic holds a tuple.
							if !strings.Contains(model, "Vergo.Outcome") {
								output = strings.Join(terms, " ")
							}
							output = "(.done " + output + ")"
						}
						for _, p := range []*core.Program{p, q} {
							if r.Fuel > 0 {
								if short, err := core.ExecuteFuel(p, args, r.Fuel-1); err != nil || short.Status != core.Exhausted {
									t.Fatalf("%s: got %+v %v with too little fuel", input, short, err)
								}
							}
							got, err := core.ExecuteFuel(p, args, r.Fuel)
							if err != nil || got.Status != status || !sameValues(got.Results, want) {
								t.Fatalf("%s: got %+v %v, want %+v", input, got, err, r)
							}
						}
						if r.Fuel > 0 {
							oracleExample(&probes, fmt.Sprintf("%s %d", input, r.Fuel-1), ".exhausted")
							input = fmt.Sprintf("%s %d", input, r.Fuel)
						}
						oracleExample(&probes, input, output)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

func firstText(items []any) (string, bool) {
	if len(items) == 0 {
		return "", false
	}
	text, ok := items[0].(string)
	return text, ok
}

// A change to a map from the caller, and what the model cannot express, stay
// unsupported.
func TestMapInputRejections(t *testing.T) {
	for name, want := range map[string]string{
		"Set1":         "expected a local or nil map",
		"SetThenGet":   "expected a local or nil map",
		"Delete":       "expected a local or nil map",
		"Clear":        "expected a local or nil map",
		"IsNil":        "which the model cannot tell from an empty map",
		"Same":         "unsupported result",
		"Make":         "unsupported result",
		"ByPoint":      "unsupported argument",
		"ByAny":        "unsupported argument",
		"Lists":        "unsupported argument",
		"Nested":       "unsupported argument",
		"Settings.Dev": "field Env of type map[string]string is not modeled",
		"Deleted":      "unresolved argument",
	} {
		if _, err := core.Load(mapInputsFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got %v", name, err)
		}
	}
}

func TestMapInputAssumptions(t *testing.T) {
	for _, name := range []string{"Get", "Set.Has", "Size", "All", "Defaults"} {
		p := evalLoad(t, mapInputsFixture, ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			text := strings.Join(slices.Collect(maps.Values(core.ModelAssumptions([]*core.Program{p}))), "\n")
			if !strings.Contains(text, "Stable map reads require unchanged entries") {
				t.Errorf("%s: got %s", name, text)
			}
		}
	}
}

// Validate accepts a lookup only with a key and a result of the map's types.
func TestMapInputValidation(t *testing.T) {
	for name, c := range map[string]struct {
		function, op string
		change       func(p *core.Program, e *core.Expr)
	}{
		"key type":     {"Get", "map-get", func(_ *core.Program, e *core.Expr) { e.Args[1] = &core.Expr{Op: "const", Type: "int", Value: "0"} }},
		"result type":  {"Get", "map-get", func(_ *core.Program, e *core.Expr) { e.Type = "uint" }},
		"no key":       {"Get", "map-get", func(_ *core.Program, e *core.Expr) { e.Args = e.Args[:1] }},
		"no map":       {"Get", "map-get", func(_ *core.Program, e *core.Expr) { e.Args[0] = e.Args[1] }},
		"nil map":      {"Get", "map-get", func(_ *core.Program, e *core.Expr) { e.Args[0] = nil }},
		"presence":     {"Get", "map-has", func(_ *core.Program, e *core.Expr) { e.Type = "int" }},
		"entry key":    {"Defaults", "map-entry", func(_ *core.Program, e *core.Expr) { e.Args[0] = &core.Expr{Op: "const", Type: "int", Value: "0"} }},
		"entry value":  {"Defaults", "map-entry", func(_ *core.Program, e *core.Expr) { e.Args[1] = &core.Expr{Op: "const", Type: "bool", Value: "true"} }},
		"entry rest":   {"Defaults", "map-entry", func(_ *core.Program, e *core.Expr) { e.Args[2] = e.Args[0] }},
		"entry type":   {"Defaults", "map-entry", func(_ *core.Program, e *core.Expr) { e.Type = "map[string]int" }},
		"entry count":  {"Defaults", "map-entry", func(_ *core.Program, e *core.Expr) { e.Args = e.Args[:2] }},
		"input type":   {"Get", "map-get", func(p *core.Program, _ *core.Expr) { p.Inputs[0] = "map[[2]uint8]int" }},
		"input nested": {"Get", "map-get", func(p *core.Program, _ *core.Expr) { p.Inputs[0] = "map[string]map[string]int" }},
		"map result":   {"Get", "map-get", func(p *core.Program, _ *core.Expr) { p.Results[0] = "map[string]int" }},
	} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, mapInputsFixture, ".", c.function)
			e := findOp(reflect.ValueOf(p), c.op)
			if e == nil || core.Validate(p) != nil {
				t.Fatal("no valid operation")
			}
			c.change(p, e)
			if core.Validate(p) == nil {
				t.Error("accepted")
			}
		})
	}
}
