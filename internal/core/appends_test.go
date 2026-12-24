package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/appends"
)

// Compare compiled Go, the evaluator and both Lean definitions for functions
// that append to an argument or a field. The slices have spare capacity, so that
// Go extends them in place.
func TestAppends(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	functions := map[string]any{
		"Added": appends.Added, "AddedTwice": appends.AddedTwice, "FromZero": appends.FromZero, "Cleared": appends.Cleared, "Skipped": appends.Skipped, "Made": appends.Made, "Copied": appends.Copied, "WithTwo": appends.WithTwo, "Separate": appends.Separate,
		"Field": appends.Field, "AppendByte": appends.AppendByte, "AppendDoubled": appends.AppendDoubled, "Maybe": appends.Maybe, "Quoted": appends.Quoted, "MaybeTwice": appends.MaybeTwice, "Pushed": appends.Pushed, "Itself": appends.Itself,
	}
	items := append(make([]appends.Item, 0, 9), appends.Item{Name: "a", N: 1}, appends.Item{N: 2})
	names := append(make([]string, 0, 9), "x", "")
	sizes := append(make([]int, 0, 9), 4, -1)
	compareFunctions(t, "./testdata/appends", functions, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[int]():
			return []int{-1, 0, 2}
		case reflect.TypeFor[bool]():
			return []bool{false, true}
		case reflect.TypeFor[uint8]():
			return []uint8{0, 0xff}
		case reflect.TypeFor[string]():
			return []string{"", "a\xff", "x"}
		case reflect.TypeFor[[]int]():
			return [][]int{nil, sizes}
		case reflect.TypeFor[[]byte]():
			return [][]byte{nil, append(make([]byte, 0, 9), 1, 2)}
		case reflect.TypeFor[appends.Item]():
			return []appends.Item{{}, {Name: "b", N: 3}}
		case reflect.TypeFor[[]appends.Item]():
			return [][]appends.Item{nil, items}
		}
		return []appends.Cart{{}, {Items: items, Names: names, Sizes: sizes, N: 5}, {Items: items[:1:1], Flags: []bool{true}}}
	})
}

func TestAppendBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	const suite = "../../testdata/conformance/m65_appends"
	for name, want := range map[string]string{
		"Forks": "two appends to one slice", "Calls": "two appends to one slice", "Mixed": "two appends to one slice",
		"Copies": "two appends to one slice", "Returned": "two appends to one slice", "Values": "two appends to one slice",
		"Shared": "something else may reach", "Element": "something else may reach", "Written": "store to read-only slice",
		"Buffer.Push": "may share an array", "Item.Move": "slice in memory that the function may write",
	} {
		if _, err := core.Load(suite, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: %v, want %q", name, err, want)
		}
	}
	assumptions := func(name string) (out []string) {
		for key := range core.ModelAssumptions([]*core.Program{evalLoad(t, suite, ".", name)}) {
			if text, ok := strings.CutPrefix(key, "append.example.org/vergo/conformance/m65."); ok {
				out = append(out, text)
			}
		}
		return out
	}
	// Only the function that is verified has to assume something. It checks
	// what its callees need.
	for name, want := range map[string][]string{
		"Cart.Add": {"Cart.Add.arg0.Items"}, "Quoted": {"Quoted.arg0"}, "Start": nil, "Cart.Count": nil,
	} {
		if got := assumptions(name); !reflect.DeepEqual(got, want) {
			t.Errorf("%s: assumptions %v, want %v", name, got, want)
		}
	}
}
