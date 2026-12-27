package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/reserved"
)

// Compare compiled Go, the evaluator and both Lean definitions for functions
// that move a slice to larger memory, with and without spare capacity, and for
// generic functions that read package tables.
func TestReservedCapacity(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	functions := map[string]any{
		"Ends": reserved.Ends, "Only": reserved.Only, "Bytes": reserved.Bytes, "Built": reserved.Built, "FromNil": reserved.FromNil, "Each": reserved.Each, "Calls": reserved.Calls,
		"Small": reserved.Small, "Large": reserved.Large,
	}
	compareFunctions(t, "./testdata/reserved", functions, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[int]():
			return []int{-1, 0, 2}
		case reflect.TypeFor[uint8]():
			return []uint8{0, 0xff}
		case reflect.TypeFor[uint16]():
			return []uint16{0, 2, 4, 5, 0x100, 0xffff}
		case reflect.TypeFor[uint32]():
			return []uint32{0, 2, 70000, 80001}
		case reflect.TypeFor[string]():
			return []string{"", "a\xff", "a longer text"}
		}
		return [][]byte{nil, {1, 2}, append(make([]byte, 0, 9), 1, 2)}
	})
}

func TestReservedCapacityBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	const fixed = " is not a known constant: "
	for name, want := range map[string]string{
		// The report of the first three names cap, but the copies are rejected for
		// two appends to one slice.
		"Forked": "cap(", "ForkedNil": "cap(", "ForkedArgument": "cap(b)",
		"Stored": "store to read-only slice", "Shared": "store to read-only slice", "IsNil": "comparison of a slice with nil", "Capacity": "cap(append(b, nil))",
		"Other": "cap(b)", "Whole": "cap(b)", "Longer": "cap(b)", "TooSmall": "cap(b)", "Less": "cap(b)", "Double": "cap(b)", "Backward": "cap(b)", "NotCopied": "cap(b)",
		"Cut": "cap(b)", "More": "cap(b)", "Else": "cap(b)", "Counted": "cap(b)", "Field": "cap(", "Words": "storage join", "Renamed": "cap(b)",
		"Filled": "filled" + fixed + "Fill can change it", "Later": "later" + fixed + "FillLater can change it", "Back": "returned" + fixed + "Return can change it",
		"Called": "called" + fixed + "Call can change it", "Pointed": "pointed" + fixed + "Address can change it",
	} {
		if _, err := core.Load("./testdata/reserved", ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: %v, want %q", name, err, want)
		}
	}
}

// strconv.Quote needs both, for strconv.appendQuotedWith and strconv.IsPrint.
func TestReservedCapacityQuote(t *testing.T) {
	p := evalLoad(t, ".", "strconv", "Quote")
	var in core.Value
	for _, b := range []byte("a\"\n\x01é\u00ad\U0001f600\xff") {
		in.Slice = append(in.Slice, uint64(b))
	}
	got, err := core.ExecuteFuel(p, []core.Value{in}, 100)
	if err != nil || got.Status != core.Returned {
		t.Fatalf("got %+v %v", got, err)
	}
	var text []byte
	for _, b := range got.Results[0].Slice {
		text = append(text, byte(b))
	}
	if want := `"a\"\n\x01é\u00ad😀\xff"`; string(text) != want {
		t.Errorf("got %s, want %s", text, want)
	}
}
