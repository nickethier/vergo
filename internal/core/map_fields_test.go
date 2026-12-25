package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const mapFieldsFixture = "../../testdata/conformance/m79_map_fields"

// Compare compiled functions that read maps in structs with the model.
func TestMapFields(t *testing.T) {
	compareNative(t, mapFieldsFixture, "TestNativeFields", "fields", map[string]shape{
		"Config.Dev": {5, false}, "Config.Team": {5, false}, "Unlabeled": {5, false}, "Config.Allows": {100, false},
		"Config.Rename": {10, false}, "Config.Missing": {15, true}, "Nested": {15, false}, "Swap": {25, false}, "Renamed": {30, false},
		"Stage": {6, false}, "Site.Stage": {7, false}, "AnyDev": {7, true}, "Staged": {6, false}, "AllDev": {8, true},
		"Load": {5, false}, "Loaded": {5, false}, "NewDev": {3, false}, "Jobs": {4, false},
	})
}

// The model has no memory for a map that two values share, so no write may
// reach one that a struct holds.
func TestMapFieldRejections(t *testing.T) {
	const late, local = "changes after a struct holds it", "expected a local or nil map"
	for name, want := range map[string]string{
		"Config.Label": local, "Config.Unlabel": local, "Later": late, "LaterInCall": late, "Stamp": local, "LaterInList": late, "LabelInList": local,
		"LaterByPointer": late,
		"LaterInLoop":    "unsupported loop map payload",
		"IsNil":          "comparison of a map with nil",
		"Total":          "not a parameter of the function",
		"Tree.Leaf":      "field Kids of type",
		"Lists.Has":      "field Of of type",
	} {
		if _, err := core.Load(mapFieldsFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got %v", name, err)
		}
	}
}

// A function that never reads the map keeps the model that skips it.
func TestMapFieldAssumption(t *testing.T) {
	for _, c := range []struct {
		fixture, function string
		want              bool
	}{
		{mapFieldsFixture, "Config.Dev", true}, {mapFieldsFixture, "Load", true}, {mapFieldsFixture, "Config.Rename", true},
		{"../../testdata/conformance/m61_cache", "Cache.Add", false},
	} {
		p := evalLoad(t, c.fixture, ".", c.function)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			if got := core.ModelAssumptions([]*core.Program{p})["map_fields"] != ""; got != c.want {
				t.Errorf("%s: got %v", c.function, got)
			}
		}
	}
}

// Validate accepts only the maps that the loader puts in a struct.
func TestMapFieldValidation(t *testing.T) {
	field := func(p *core.Program, name string) *core.Field {
		for _, r := range p.Records {
			for i := range r.Fields {
				if r.Fields[i].Name == name {
					return &r.Fields[i]
				}
			}
		}
		t.Fatal("no field")
		return nil
	}
	for name, c := range map[string]struct {
		field, to string
	}{
		"key type":       {"Labels", "map[[2]uint8]string"},
		"nested map":     {"Labels", "map[string]map[string]string"},
		"list elements":  {"Labels", "map[string][]string"},
		"other elements": {"Labels", "map[string]bool"},
		"unknown struct": {"Limits", "map[string]record:none"},
		"cycle":          {"Limits", ""},
	} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, mapFieldsFixture, ".", "Config.Dev")
			if core.Validate(p) != nil {
				t.Fatal("not valid")
			}
			if c.to == "" {
				c.to = "map[string]" + p.Inputs[0]
			}
			field(p, c.field).Type = c.to
			if core.Validate(p) == nil {
				t.Error("accepted")
			}
		})
	}
	p := evalLoad(t, mapFieldsFixture, ".", "Config.Dev")
	e := findOp(reflect.ValueOf(p), "map-get")
	e.Args[0].Type = "map[string]int"
	if core.Validate(p) == nil {
		t.Error("accepted a field with another type")
	}
}
