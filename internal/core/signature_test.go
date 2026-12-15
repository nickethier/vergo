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
			values, state := tc.p.splitResults()
			if !slices.Equal(values, tc.values) || state != tc.state {
				t.Fatalf("got %v and %q, want %v and %q", values, state, tc.values, tc.state)
			}
		})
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
	again, boundary, err := RenderWithInterface(&decoded, "auto")
	if err != nil {
		t.Fatal(err)
	}
	if model != again || !reflect.DeepEqual(plan, boundary) {
		t.Fatal("receiver rendering changed across IR round trip")
	}
}
