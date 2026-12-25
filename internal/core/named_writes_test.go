package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/named"
)

// Compare compiled Go, the evaluator and both Lean definitions for functions
// that call pointer methods on a slice, a number, a bool or a string.
func TestNamedWrites(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	functions := map[string]any{
		"Added": named.Added, "Dropped": named.Dropped, "Stored": named.Stored, "Popped": named.Popped, "Raised": named.Raised,
		"Flipped": named.Flipped, "Joined": named.Joined, "Noted": named.Noted, "All": named.All, "Kept": named.Kept,
		"Collected": named.Collected, "Folded": named.Folded, "Listed": named.Listed,
	}
	compareFunctions(t, "./testdata/named", functions, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[int]():
			return []int{-1, 0, 1, 2}
		case reflect.TypeFor[bool]():
			return []bool{false, true}
		case reflect.TypeFor[uint8]():
			return []uint8{0, 1, 0x80, 0xff}
		case reflect.TypeFor[string]():
			return []string{"", "x", "a\xff"}
		case reflect.TypeFor[[]int]():
			return [][]int{nil, {7}, append(make([]int, 0, 9), 4, -1)}
		}
		return [][]string{nil, {"x"}, append(make([]string, 0, 9), "a\xff", "x", "")}
	})
}

// A variable that a pointer method changes has the same limits as a struct.
func TestNamedWriteBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]string{
		"Codes.Put": "expected a struct, number, bool, string or slice receiver", "Grid.Put": "expected a struct, number, bool, string or slice receiver",
		"Stack.First": "store to read-only slice", "Stack.Fork": "two appends to one slice",
		"Order": "Go does not order a field read", "Leak": "unsupported result", "Shared": "unsupported argument",
		"Delayed": "append to a slice that something else may reach",
	} {
		if _, err := core.Load("../../testdata/conformance/m67_named", ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: %v, want %q", name, err, want)
		}
	}
}

// Validate must reject serialized IR that calls a method on another state, loses
// what a method wrote, or gives back another state than the method left.
func TestNamedWriteForgery(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	load := func(name string) *core.Program {
		p, err := core.Load("../../testdata/conformance/m67_named", ".", name)
		if err != nil {
			t.Fatal(err)
		}
		if err := core.Validate(p); err != nil {
			t.Fatal(err)
		}
		return p
	}
	reject := func(name string, change func(p *core.Program)) {
		p := load(name)
		change(p)
		if core.Validate(p) == nil {
			t.Errorf("%s: forged program passes", name)
		}
	}
	reject("Once", func(p *core.Program) {
		stores := p.Entry.ReceiverStores
		for i, s := range stores {
			if s.Call {
				p.Entry.ReceiverStores = append(stores[:i:i], stores[i+1:]...)
				return
			}
		}
		t.Fatal("no call")
	})
	reject("Once", func(p *core.Program) { p.OwnFuel = false })
	reject("Tags.Add", func(p *core.Program) { p.OwnFuel = false })
	reject("Tags.Add", func(p *core.Program) { p.Entry.ReceiverStores = nil; p.Entry.No.ReceiverStores = nil })
	reject("Tags.Add", func(p *core.Program) {
		n := p.Entry.No
		n.Values[len(n.Values)-1] = &core.Expr{Op: "arg", Type: p.Inputs[0]}
	})
}
