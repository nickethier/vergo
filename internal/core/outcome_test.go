package core_test

import (
	"errors"
	"os"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestOutcomeSnapshots(t *testing.T) {
	dir := computedStoreFixture(t)
	writer := evalLoad(t, dir, ".", "Change")
	args := []core.Value{{Slice: []uint64{7}}, {}, {Word: 2}}
	o, err := core.Execute(writer, args)
	if err != nil || o.Status != core.Returned || !reflect.DeepEqual(o.Results, []core.Value{{Word: 7}}) || !reflect.DeepEqual(o.PostState, []core.Value{{Slice: []uint64{9}}}) || args[0].Slice[0] != 7 {
		t.Fatalf("slice update: %+v %v", o, err)
	}
	receiver := evalLoad(t, "../../testdata/conformance/m12_conditional_mutation", ".", "Counter.IncIf")
	o, err = core.Execute(receiver, []core.Value{fields(5, 2), {Word: 1}})
	if err != nil || o.Status != core.Returned || !reflect.DeepEqual(o.Results, []core.Value{{Word: 5}}) || !reflect.DeepEqual(o.PostState, []core.Value{fields(6, 2)}) {
		t.Fatalf("receiver update: %+v %v", o, err)
	}
	pair := evalLoad(t, mapsFixture, ".", "Increment")
	args = []core.Value{{Word: 1}, {Word: 1}, fields(0, 0, 0, 0), fields(0, 0, 0, 0), {}}
	o, err = core.Execute(pair, args)
	if err != nil || o.Status != core.Returned || len(o.Results) != 0 || !reflect.DeepEqual(o.PostState, []core.Value{fields(1, 1, 0, 0), fields(1, 1, 0, 0)}) {
		t.Fatalf("map observer: %+v %v", o, err)
	}
	args[0].Word = 0
	o, err = core.Execute(pair, args)
	if err != nil || !reflect.DeepEqual(o, core.Outcome{Status: core.Panicked, Cause: core.ErrPanic}) || o.Cause.Error() != "panic" {
		t.Fatalf("nil map: %+v %v", o, err)
	}
}

func TestOutcomeFailure(t *testing.T) {
	dir := computedStoreFixture(t)
	p := evalLoad(t, dir, ".", "BeforeCall")
	for _, tc := range []struct {
		index         uint64
		cause, legacy error
	}{
		{1, core.ErrBounds, core.ErrInvalid},
		{0, core.ErrDivideByZero, core.ErrDivideByZero},
	} {
		args := []core.Value{{Slice: []uint64{2}}, {Word: tc.index}, {}}
		o, err := core.Execute(p, args)
		if err != nil || !reflect.DeepEqual(o, core.Outcome{Status: core.Panicked, Cause: tc.cause}) {
			t.Fatalf("failed write: %+v %v", o, err)
		}
		if values, err := core.Eval(p, args); err != tc.legacy || values != nil {
			t.Fatalf("legacy error: %v %v", values, err)
		}
	}
	q := evalLoad(t, "../../testdata/conformance/m13_control_flow", ".", "Early")
	args := []core.Value{{Word: 42}, {}}
	o, err := core.ExecuteFuel(q, args, 0)
	if err != nil || !reflect.DeepEqual(o, core.Outcome{Status: core.Exhausted, Cause: core.ErrFuel}) {
		t.Fatalf("fuel: %+v %v", o, err)
	}
	o, err = core.ExecuteFuel(q, args, 1)
	if err != nil || !reflect.DeepEqual(o, core.Outcome{Status: core.Returned, Results: []core.Value{{Word: 42}}}) {
		t.Fatalf("return: %+v %v", o, err)
	}
	args[1].Word = 256
	if o, err := core.Execute(q, args); !errors.Is(err, core.ErrInvalid) || o.Status != 0 {
		t.Fatalf("bad argument: %+v %v", o, err)
	}
	if o, err := core.Execute(nil, nil); err == nil || o.Status != 0 {
		t.Fatalf("invalid program: %+v %v", o, err)
	}
}

func TestOutcomeStorage(t *testing.T) {
	dir := computedStoreFixture(t)
	if err := os.WriteFile(dir+"/storage.go", []byte(`package probe
func Short(x []uint64) []uint64 {return x[:1:1]}
func Capacity(x []uint64) []uint64 {return make([]uint64,len(x),1)}
func Large(x []uint64) []uint64 {return make([]uint64,len(x),1<<25)}
`), 0600); err != nil {
		t.Fatal(err)
	}
	for name, n := range map[string]int{"Short": 0, "Capacity": 2} {
		p := evalLoad(t, dir, ".", name)
		args := []core.Value{{Slice: make([]uint64, n)}}
		if o, err := core.Execute(p, args); err != nil || !reflect.DeepEqual(o, core.Outcome{Status: core.Panicked, Cause: core.ErrBounds}) {
			t.Fatalf("%s: %+v %v", name, o, err)
		}
	}
	p := evalLoad(t, dir, ".", "Large")
	if o, err := core.Execute(p, []core.Value{{}}); !errors.Is(err, core.ErrInvalid) || o.Status != 0 {
		t.Fatalf("host allocation cap: %+v %v", o, err)
	}
}
