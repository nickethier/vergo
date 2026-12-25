package config

import (
	"encoding/json"
	"fmt"
	"math"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"testing"
)

type row struct {
	Name string
	In   []any // strings are in hexadecimal, after an x, and a struct is a list
	Out  []any
	Fuel int // the visits to the loop header
}

type (
	list    struct{ List []any }
	entries struct{ Map []any }
)

func encode(v reflect.Value) any {
	switch v.Kind() {
	case reflect.String:
		return fmt.Sprintf("x%x", v.String())
	case reflect.Struct:
		fields := []any{}
		for i := range v.NumField() {
			fields = append(fields, encode(v.Field(i)))
		}
		return fields
	case reflect.Pointer: // A flag, and the struct that it points to.
		if v.IsNil() {
			return []any{"false", encode(reflect.Zero(v.Type().Elem()))}
		}
		return []any{"true", encode(v.Elem())}
	case reflect.Slice:
		l := list{[]any{}}
		for i := range v.Len() {
			l.List = append(l.List, encode(v.Index(i)))
		}
		return l
	case reflect.Map:
		m := entries{[]any{}}
		for i := v.MapRange(); i.Next(); {
			m.Map = append(m.Map, []any{encode(i.Key()), encode(i.Value())})
		}
		// The same map must have the same list before and after a call.
		slices.SortFunc(m.Map, func(a, b any) int { return strings.Compare(fmt.Sprint(a), fmt.Sprint(b)) })
		return m
	}
	return fmt.Sprint(v)
}

// TestNativeFields prints compiled Go observations for the differential test in
// internal/core.
func TestNativeFields(t *testing.T) {
	show := func(name string, fuel int, in, out []any) {
		r := row{Name: name, Fuel: fuel}
		for _, v := range in {
			r.In = append(r.In, encode(reflect.ValueOf(v)))
		}
		for _, v := range out {
			r.Out = append(r.Out, encode(reflect.ValueOf(v)))
		}
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("fields/%d %s\n", strconv.IntSize, data)
	}
	list := func(v ...any) []any { return v }
	limits := map[string]Limit{"jobs": {3, true}, "disk": {math.MinInt, false}, "": {math.MaxInt, true}}
	configs := []Config{
		{},
		{Name: "a", Labels: map[string]string{}, Limits: map[string]Limit{}},
		{Name: "b", Labels: map[string]string{"env": "dev", "team": ""}, Limits: limits},
		{Labels: map[string]string{"env": "Dev", "frozen": "", "": "dev"}, Limits: map[string]Limit{"jobs": {}}},
		{Labels: map[string]string{"team": "é", "ENV": "dev"}},
	}
	for i, c := range configs {
		show("Config.Dev", 0, list(c), list(c.Dev()))
		show("Config.Team", 0, list(c), list(c.Team()))
		show("Unlabeled", 0, list(c), list(Unlabeled(c)))
		for _, name := range []string{"", "jobs", "disk", "none"} {
			for _, n := range []int{math.MinInt, 0, 3, 4, math.MaxInt} {
				show("Config.Allows", 0, list(c, name, n), list(c.Allows(name, n)))
			}
		}
		for _, name := range []string{"", "new"} {
			after := c
			after.Rename(name)
			show("Config.Rename", 0, list(c, name), list(after))
		}
		for _, key := range []string{"", "first", "last"} {
			first, last := Renamed(c, "new", key)
			show("Renamed", 0, list(c, "new", key), list(first, last))
			first, last = Renamed(c, key, key)
			show("Renamed", 0, list(c, key, key), list(first, last))
		}
		for _, keys := range [][]string{nil, {"env"}, {"env", "env", "", "team", "none"}} {
			show("Config.Missing", len(keys)+1, list(c, keys), list(c.Missing(keys)))
		}
		for _, key := range []string{"", "env", "none"} {
			v, ok := Nested(Service{i, c}, key)
			show("Nested", 0, list(Service{i, c}, key), list(v, ok))
		}
		for _, other := range configs {
			a, b := Swap(c, other)
			show("Swap", 0, list(c, other), list(a, b))
		}
	}
	for _, env := range []map[string]string{nil, {}, {"NAME": "x"}, {"NAME": "", "env": "dev"}, {"env": "test"}} {
		show("Load", 0, list(env), list(Load(env)))
		name, dev := Loaded(env)
		show("Loaded", 0, list(env), list(name, dev))
	}
	sites := []*Site{nil, {}}
	show("Stage", 0, list((*Config)(nil)), list(Stage(nil)))
	for i := range configs {
		show("Stage", 0, list(&configs[i]), list(Stage(&configs[i])))
		sites = append(sites, &Site{i, &configs[i]})
	}
	for i, s := range sites {
		show("Site.Stage", 0, list(s), list(s.Stage()))
		visits := 1 + slices.IndexFunc(sites[i:], func(s *Site) bool { return s.Stage() == "dev" })
		if visits == 0 {
			visits = len(sites[i:]) + 1
		}
		show("AnyDev", visits, list(sites[i:]), list(AnyDev(sites[i:])))
	}
	dev := map[string]string{"env": "dev"}
	for i := range configs {
		visits := 1
		if configs[i].Dev() {
			visits = 3
		}
		show("AllDev", visits, list(configs[i:i+1], dev), list(AllDev(configs[i:i+1], dev)))
	}
	show("AllDev", 2, list([]Config(nil), dev), list(AllDev(nil, dev)))
	show("AllDev", 4, list([]Config{configs[2], configs[2]}, dev), list(AllDev([]Config{configs[2], configs[2]}, dev)))
	show("AllDev", 2, list(configs[2:3], map[string]string{}), list(AllDev(configs[2:3], map[string]string{})))
	for _, env := range []string{"", "env", "other"} {
		show("Staged", 0, list(env, true), list(Staged(env, true)))
		show("Staged", 0, list(env, false), list(Staged(env, false)))
		show("NewDev", 0, list("a", env), list(NewDev("a", env)))
	}
	for _, n := range []int{math.MinInt, 4, 5, math.MaxInt} {
		show("Jobs", 0, list("a", n), list(Jobs("a", n)))
	}
}

// TestShared shows what the rejected probes guard against: the struct sees a
// write that comes after it got the map.
func TestShared(t *testing.T) {
	if !Later("env") || !LaterInCall("env") || LaterByPointer(true) != "dev" || !LaterInList("env") {
		t.Error("the struct has a copy of the map")
	}
	a := Config{Labels: map[string]string{}}
	b := a
	if a.Label("env", "dev"); !b.Dev() {
		t.Error("the second struct has a copy of the map")
	}
}
