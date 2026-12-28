package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/elements"
)

const elementsFixture = "../../testdata/conformance/m103_elements"

// Compare compiled Go, the evaluator and both Lean definitions for pointer
// methods on elements of a slice.
func TestSliceElements(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	compareFunctions(t, "./testdata/elements", map[string]any{
		"Deposited": elements.Deposited, "Withdrawn": elements.Withdrawn, "Transferred": elements.Transferred, "Moved": elements.Moved,
		"Limited": elements.Limited, "Reset": elements.Reset, "Spent": elements.Spent, "Paid": elements.Paid, "Coded": elements.Coded,
		"Followed": elements.Followed, "Before": elements.Before, "Replaced": elements.Replaced, "Indexed": elements.Indexed,
		"Region2": elements.Region2, "Local": elements.Local, "Grown": elements.Grown, "Each": elements.Each, "Total": elements.Total,
		"Swapped": elements.Swapped, "Closed": elements.Closed, "Empty": elements.Empty,
	}, func(typ reflect.Type) any {
		if typ == reflect.TypeFor[uint8]() {
			return []uint8{0, 1, 3, 255}
		}
		return []int{-1, 0, 1, 3}
	})
}

// Go takes the address of the element before the call. It panics for a nil bank or
// one without accounts, even if the called method ignores its receiver.
func TestSliceElementOfNil(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	p := evalLoad(t, elementsFixture, ".", "Bank.Limit")
	restored, model := replayModel(t, p)
	bank := func(notNil uint64, accounts ...core.Value) core.Value {
		return core.Value{Fields: []core.Value{{Word: notNil}, {Fields: []core.Value{{Fields: accounts}, {}}}}}
	}
	var probes strings.Builder
	for lean, arg := range map[string]core.Value{
		"⟨false, ⟨[], 0⟩⟩":       bank(0),
		"⟨false, ⟨[⟨7, 9⟩], 0⟩⟩": bank(0, core.Value{Fields: []core.Value{{Word: 7}, {Word: 9}}}),
		"⟨true, ⟨[], 0⟩⟩":        bank(1),
		"⟨true, ⟨[⟨7, 9⟩], 0⟩⟩":  bank(1, core.Value{Fields: []core.Value{{Word: 7}, {Word: 9}}}),
	} {
		returns := lean == "⟨true, ⟨[⟨7, 9⟩], 0⟩⟩"
		for _, q := range []*core.Program{p, restored} {
			got, err := core.Execute(q, []core.Value{arg})
			if err != nil || (got.Status == core.Returned) != returns || returns && got.Results[0].Word != 8 {
				t.Errorf("%s: got %+v, %v", lean, got, err)
			}
		}
		output := ".panic"
		if returns {
			output = "(.done 8)"
		}
		oracleExample(&probes, " "+lean, output)
	}
	checkOracleLean(t, model, probes.String())
}

// The copy of a method finds its element through the slice. These functions could
// replace the slice, read the element under another name, or depend on an order
// that Go leaves open.
func TestSliceElementBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	const (
		direct  = "expected a direct collection access"
		order   = "Go does not order"
		written = "may have overwritten"
	)
	for name, want := range map[string]string{
		"Bank.Two":       "another pointer that may lead to the same memory",
		"Bank.Whole":     "receiver passed to something other than its own method",
		"Bank.Slice":     written,
		"Bank.Address":   "receiver field address escapes or aliases",
		"Bank.Literal":   "something else that can lead to the same slice",
		"Bank.Grown":     order,
		"Bank.Counted":   "the index of an element whose address is taken calls a function",
		"Bank.Indexed":   order,
		"Bank.Bumped":    "ambiguous scalar read and borrow",
		"Bank.Unordered": order,
		"Bank.Appended":  direct,
		"Bank.Value":     direct,
		"Bank.Deferred":  direct,
		"Bank.Kept":      direct,
		"Bank.Moved":     direct,
		"Other":          written,
		"Struct":         written,
		"Copy":           written,
		"Argument":       "a slice argument, which belongs to the caller",
		"Nested.Deposit": "itself in an element of a slice",
		"Linked.Deposit": "is not modeled",
		"Tree.Clear":     "can lead to that slice",
	} {
		if _, err := core.Load(elementsFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// In code for every type of label, the types do not say what a label leads to.
func TestSliceElementGenericCode(t *testing.T) {
	t.Setenv("GOWORK", "off")
	if _, err := core.Load("testdata/elements", ".", "Vaulted"); err == nil || !strings.Contains(err.Error(), "expected a direct collection access") {
		t.Errorf("got %v", err)
	}
}
