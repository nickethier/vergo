package core_test

import (
	"encoding/json"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// A by-value peer, an explicit result of receiver type, a store before
// the branch and a branch-local signed operation exercise all three slots.
func receiverReplayFixture() *core.Program {
	const id = "record:probe.Counter"
	self := &core.Expr{Op: "arg", Type: id}
	peer := &core.Expr{Op: "arg", Type: id, ID: 1}
	enabled := &core.Expr{Op: "arg", Type: "bool", ID: 2}
	before := &core.Expr{Op: "field", Type: "int", Args: []*core.Expr{self}}
	other := &core.Expr{Op: "field", Type: "int", Args: []*core.Expr{peer}}
	add := &core.Expr{Op: "+", Type: "int", Args: []*core.Expr{before, other}}
	exit := func(n *core.Expr) *core.Node {
		return &core.Node{Kind: "return", Values: []*core.Expr{self, before, {Op: "struct", Type: id, Args: []*core.Expr{n, enabled}}}}
	}
	yes, no := exit(add), exit(before)
	yes.Checks = []*core.Expr{add}
	yes.ReceiverStores = []core.ReceiverStore{{Field: 0, Value: add}}
	return &core.Program{
		Version: 2, Bits: 32, WritableReceiver: true, Package: "probe", Function: "Counter.Update",
		Records: map[string]core.Record{id: {Name: "Counter", Fields: []core.Field{{Name: "N", Type: "int"}, {Name: "Enabled", Type: "bool"}}}},
		Inputs:  []string{id, id, "bool"}, Results: []string{id, "int", id},
		Entry: &core.Node{Kind: "branch", Cond: enabled, Yes: yes, No: no, ReceiverStores: []core.ReceiverStore{{Field: 1, Value: enabled}}},
	}
}

func TestReceiverReplay(t *testing.T) {
	data, err := json.Marshal(receiverReplayFixture())
	if err != nil {
		t.Fatal(err)
	}
	for name, corrupt := range map[string]func(*core.Program){
		"wrong version": func(p *core.Program) { p.Version = 3 },
		"mixed logs":    func(p *core.Program) { p.ReceiverStores = p.Entry.ReceiverStores },
		"lost effect":   func(p *core.Program) { p.WritableReceiver = false },
		"wrong branch": func(p *core.Program) {
			n := p.Entry
			n.No.ReceiverStores, n.Yes.ReceiverStores = n.Yes.ReceiverStores, nil
			n.No.Checks = n.Yes.Checks
		},
		"lost prefix":              func(p *core.Program) { p.Entry.ReceiverStores = nil },
		"missing state":            func(p *core.Program) { p.Entry.No.Values = p.Entry.No.Values[:2] },
		"swapped result and state": func(p *core.Program) { v := p.Entry.Yes.Values; v[0], v[2] = v[2], v[0] },
		"bad store type":           func(p *core.Program) { p.Entry.Yes.ReceiverStores[0].Field = 1 },
		"sibling check":            func(p *core.Program) { n := p.Entry; n.No.Checks, n.Yes.Checks = n.Yes.Checks, nil },
		"unchecked arithmetic":     func(p *core.Program) { p.Entry.Yes.Checks = nil },
		"panic after prefix":       func(p *core.Program) { p.Entry.No = &core.Node{Kind: "panic"} },
		"zero divisor": func(p *core.Program) {
			n := p.Entry.Yes
			for _, a := range []*core.Expr{n.Checks[0], n.ReceiverStores[0].Value, n.Values[2].Args[0]} {
				a.Op = "/"
				a.Args[1] = &core.Expr{Op: "const", Type: "int", Value: "0"}
			}
		},
		"no writes": func(p *core.Program) {
			n := p.Entry
			n.ReceiverStores = nil
			n.Yes.ReceiverStores = nil
			for _, exit := range []*core.Node{n.Yes, n.No} {
				exit.Values[2] = exit.Values[0]
			}
		},
	} {
		t.Run(name, func(t *testing.T) {
			var p core.Program
			if err := json.Unmarshal(data, &p); err != nil {
				t.Fatal(err)
			}
			if err := core.Validate(&p); err != nil {
				t.Fatal(err)
			}
			corrupt(&p)
			if err := core.Validate(&p); err == nil {
				t.Fatal("accepted inconsistent receiver IR")
			}
		})
	}
}

func TestReceiverReplayBudget(t *testing.T) {
	p := receiverReplayFixture()
	// Shared continuations are charged on each incoming path.
	for i := 0; i < 13; i++ {
		p.Entry = &core.Node{Kind: "branch", Cond: p.Entry.Cond, Yes: p.Entry, No: p.Entry}
		if i == 4 {
			if err := core.Validate(p); err != nil {
				t.Fatal(err)
			}
		}
	}
	if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), "limit") {
		t.Fatalf("expanded branches: %v", err)
	}
	p = receiverReplayFixture()
	e := &core.Expr{Op: "+", Type: "int"}
	e.Args = []*core.Expr{e, e}
	p.Entry.Yes.ReceiverStores[0].Value = e
	if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), "limit") {
		t.Fatalf("cyclic operand: %v", err)
	}
}
