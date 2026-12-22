package core

import (
	"encoding/json"
	"reflect"
	"slices"
	"strings"
	"testing"
)

func TestSplitResults(t *testing.T) {
	const record = "record:example.org/store.Header"
	for _, tc := range []struct {
		name   string
		p      Program
		values []string
		state  string
	}{
		{"value copy", Program{Inputs: []string{record}, Results: []string{record}}, []string{record}, ""},
		{"receiver store", Program{Inputs: []string{record}, Results: []string{record}, WritableReceiver: true}, nil, record},
		{"slice store", Program{Inputs: []string{"[]uint64"}, Results: []string{"[]uint64"}, Writable: true}, nil, "[]uint64"},
		{"partition", Program{Inputs: []string{"[]uint64", "int", "int", "int"}, Results: []string{"int", "bool", "[]uint64"}, Writable: true}, []string{"int", "bool"}, "[]uint64"},
		{"mixed repeated", Program{Results: []string{"int", "bool", "int", "uint16"}}, []string{"int", "bool", "int", "uint16"}, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			values, state := tc.p.ValueResults()
			if !slices.Equal(values, tc.values) || state != tc.state {
				t.Fatalf("got %v and %q, want %v and %q", values, state, tc.values, tc.state)
			}
		})
	}
}

func TestSnapshotSignature(t *testing.T) {
	const record = "record:example.org/store.Header"
	p := Program{
		Version: wireVersion(recordSnapshots),
		Inputs:  []string{"uintptr", record, "uintptr", "bool"},
		Results: []string{"uint16", "uintptr", record},
	}
	state, args, values := p.SnapshotSignature()
	if state != record || !slices.Equal(args, []string{"uintptr", "bool"}) || !slices.Equal(values, []string{"uint16", "uintptr"}) {
		t.Fatalf("snapshot %q, args %v, results %v", state, args, values)
	}
	if cap(values) != len(values) {
		t.Fatal("appending to ordinary results could overwrite the snapshot")
	}

	// A state-only writer still has a snapshot, even with no Go values.
	p.Inputs, p.Results = p.Inputs[:2], p.Results[2:]
	if state, args, values := p.SnapshotSignature(); state != record || len(args) != 0 || len(values) != 0 {
		t.Fatalf("snapshot %q, args %v, results %v", state, args, values)
	}
}

func TestPlanCallResultSignature(t *testing.T) {
	q := &Program{Function: "partition", Bits: 64, Writable: true, Inputs: []string{"[]uint64", "int", "int", "int"}, Results: []string{"int", "bool", "[]uint64"}}
	caller := &view{p: &Program{Function: "sort", Bits: 64, Writable: true, Callees: []*Program{q}}, signed: true}
	caller.planValues()
	callee, err := planLayout(q, planPolicy{})
	if err != nil {
		t.Fatal(err)
	}
	callee.planValues()
	check := func(abi RenderInterface) error {
		return caller.planCall(0, q, callInterface{encoding: callee.encoding, boundary: abi})
	}
	if err := check(callee.describe()); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name, reason string
		change       func(*RenderInterface)
	}{
		{"target", "target width", func(a *RenderInterface) { a.Bits = 32 }},
		{"spurious receiver", "argument roles", func(a *RenderInterface) { a.ReadOnlyReceiver = true }},
		{"spurious witness", "argument roles", func(a *RenderInterface) { a.MapOrder = true }},
		{"lost effect", "post-state effect", func(a *RenderInterface) { a.Writable = false }},
		{"lost state", "result count", func(a *RenderInterface) { a.Results = a.Results[:2] }},
		{"wrong state", "post-state", func(a *RenderInterface) { a.Results[2] = a.Results[0] }},
		{"wrong order", "result 1", func(a *RenderInterface) { a.Results[0], a.Results[1] = a.Results[1], a.Results[0] }},
		{"wrong signedness", "signedness", func(a *RenderInterface) { a.Results[0].Signed = false }},
		{"wrong width", "width", func(a *RenderInterface) { a.Results[0].Width = 32 }},
		{"wrong length bound", "collection domain", func(a *RenderInterface) { a.Binders[0].Value.Max = "1" }},
		{"missing element", "collection domain", func(a *RenderInterface) { a.Results[2].Element = nil }},
		{"missing binder", "argument count", func(a *RenderInterface) { a.Binders = a.Binders[:3] }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			abi := callee.describe()
			tc.change(&abi)
			if err := check(abi); err == nil || !strings.Contains(err.Error(), tc.reason) {
				t.Fatalf("expected %q, got %v", tc.reason, err)
			}
		})
	}
}

func TestReceiverRenderRoundTrip(t *testing.T) {
	p, err := Load("../../testdata/conformance/m12_conditional_mutation", ".", "Stats.Accumulate")
	if err != nil {
		t.Fatal(err)
	}
	model, plan, err := RenderWithInterface(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	data, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	var decoded Program
	if err := json.Unmarshal(data, &decoded); err != nil {
		t.Fatal(err)
	}
	RestoreInputNames(&decoded, p)
	again, boundary, err := RenderWithInterface(&decoded, "auto")
	if err != nil {
		t.Fatal(err)
	}
	if model != again || !reflect.DeepEqual(plan, boundary) {
		t.Fatal("receiver rendering changed across IR round trip")
	}
}

func TestOperationTypesAndEffects(t *testing.T) {
	// Same-width values can require different domains. A shift can also
	// have an independently typed count and a discarded fault check.
	for _, bits := range []int{32, 64} {
		e := &Expr{Op: ">>", Type: "uintptr", Args: []*Expr{
			{Op: "arg", Type: "uintptr"}, {Op: "arg", Type: "int", ID: 1},
		}}
		p := &Program{Version: 1, Bits: bits, Inputs: []string{"uintptr", "int"}, Results: []string{"uintptr"},
			Entry: &Node{Kind: "return", Checks: []*Expr{e}, Values: []*Expr{e}}}
		if err := Validate(p); err != nil {
			t.Fatal(err)
		}
		op := p.operation(e)
		x, y := op.operand(0), op.operand(1)
		if op.result != x.semanticType || x.role != valueRole || x.signed || !y.signed || x.width != bits || y.width != bits ||
			x.semanticType == p.resolveType("uint") || op.site != -1 || op.check != checkShift || !op.localCheckMayPanic() {
			t.Fatalf("wrong operation %+v (%+v,%+v)", op, x, y)
		}
		if o, err := Execute(p, []Value{{Word: 1}, {Word: ^uint64(0)}}); err != nil || o.Cause != ErrNegativeShift {
			t.Fatalf("lost signed shift check: %+v %v", o, err)
		}
		e.Args[1].Type = "uint"
		if Validate(p) == nil {
			t.Fatal("accepted a same-width unsigned count in a signed slot")
		}
		e.Args[1].Type = "int"
		e.Args = e.Args[:1]
		if Validate(p) == nil {
			t.Fatal("accepted missing shift count")
		}
	}
}
