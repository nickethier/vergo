package core

import (
	"encoding/json"
	"strings"
	"testing"
)

func TestReceiverBoundary(t *testing.T) {
	const id = "record:example.org/store.Header"
	method := func(name string) *Program {
		return &Program{Version: 1, Package: "example.org/store", Function: "Header." + name, Bits: 64,
			ReadOnlyReceiver: true, Inputs: []string{id}, Results: []string{"bool"},
			Records: map[string]Record{id: {Name: "Header", Fields: []Field{{Name: "valid", Type: "bool"}}}},
			Entry:   &Node{Kind: "return", Values: []*Expr{{Op: "field", Type: "bool", Args: []*Expr{{Op: "arg", Type: id}}}}},
		}
	}
	caller := func() *Program {
		p := method("Accepts")
		p.Callees = []*Program{method("Valid")}
		call := &Expr{Op: "call", Type: "bool", Args: []*Expr{{Op: "arg", Type: id}}}
		p.Entry.Checks = []*Expr{call}
		p.Entry.Values = []*Expr{call}
		return p
	}
	p := caller()
	data, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	var roundTrip Program
	if err = json.Unmarshal(data, &roundTrip); err != nil {
		t.Fatal(err)
	}
	if err = Validate(&roundTrip); err != nil {
		t.Fatal(err)
	}
	if !roundTrip.ReadOnlyReceiver || !roundTrip.Callees[0].ReadOnlyReceiver {
		t.Fatal("serialized IR lost receiver domain")
	}
	_, plan, err := RenderWithInterface(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	if !plan.ReadOnlyReceiver || len(plan.Callees) != 1 || !plan.Callees[0].ReadOnlyReceiver {
		t.Fatalf("missing receiver domain: %+v", plan)
	}
	for _, tc := range []struct {
		name, reason string
		change       func(*Program)
	}{
		{"marker dropped", "incompatible read-only receiver", func(p *Program) { p.Callees[0].ReadOnlyReceiver = false }},
		{"value parent", "incompatible read-only receiver", func(p *Program) { p.ReadOnlyReceiver = false }},
		{"other type", "invalid read-only receiver identity", func(p *Program) { p.Function = "Other.Valid" }},
		{"other package", "invalid read-only receiver identity", func(p *Program) { p.Package = "other" }},
		{"extra argument", "single scalar result", func(p *Program) { p.Inputs = append(p.Inputs, "int") }},
		{"reference field", "scalar or collection leaves", func(p *Program) {
			r := p.Records[id]
			r.Fields[0].Type = zoneType
			p.Records = map[string]Record{id: r}
			p.Callees[0].Records = p.Records
		}},
		{"copy instead of receiver", "original receiver", func(p *Program) {
			p.Entry.Values[0].Args[0] = &Expr{Op: "struct", Type: id, Args: []*Expr{{Op: "const", Type: "bool", Value: "false"}}}
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := caller()
			tc.change(p)
			if err := Validate(p); err == nil || !strings.Contains(err.Error(), tc.reason) {
				t.Fatalf("wanted %q, got %v", tc.reason, err)
			}
		})
	}
}
