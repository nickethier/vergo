package core_test

import (
	"encoding/json"
	"errors"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func arrayCopyProgram() *core.Program {
	const array = "[2]uint16"
	a := &core.Expr{Op: "arg", Type: array}
	i := &core.Expr{Op: "arg", Type: "int", ID: 1}
	x := &core.Expr{Op: "const", Type: "uint16", Value: "65535"}
	update := &core.Expr{Op: "store", Type: array, Args: []*core.Expr{a, i, x}}
	return &core.Program{
		Version: 1, Bits: 32, Inputs: []string{array, "int"}, Results: []string{array, array, array},
		Entry: &core.Node{Kind: "return", Checks: []*core.Expr{update}, Values: []*core.Expr{a, update, {Op: "zero-array", Type: array}}},
	}
}

func TestArrayValueBoundary(t *testing.T) {
	p := arrayCopyProgram()
	a := []uint64{10, 20}
	out, err := core.Eval(p, []core.Value{{Slice: a}, {Word: 1}})
	want := []core.Value{{Slice: []uint64{10, 20}}, {Slice: []uint64{10, 65535}}, {Slice: []uint64{0, 0}}}
	if err != nil || !reflect.DeepEqual(out, want) {
		t.Fatalf("got %v, %v", out, err)
	}
	out[0].Slice[0] = 77
	out[1].Slice[1] = 33
	if a[0] != 10 || a[1] != 20 || out[1].Slice[0] != 10 || out[0].Slice[1] != 20 {
		t.Fatal("array values alias input or each other")
	}
	for _, bad := range [][]core.Value{
		{{Slice: []uint64{1}}, {}}, {{Slice: []uint64{1, 2, 3}}, {}}, {{Slice: []uint64{65536, 0}}, {}},
		{{Slice: a}, {Word: 2}}, {{Slice: a}, {Word: ^uint64(0)}}, {{Slice: a, Word: 1}, {}},
	} {
		if _, err := core.Eval(p, bad); !errors.Is(err, core.ErrInvalid) {
			t.Errorf("invalid arguments %v: %v", bad, err)
		}
	}
}

func TestCollectionTampering(t *testing.T) {
	data, err := json.Marshal(arrayCopyProgram())
	if err != nil {
		t.Fatal(err)
	}
	for name, mutate := range map[string]func(*core.Program){
		"wrong length":  func(p *core.Program) { p.Inputs[0] = "[1]uint16" },
		"wrong element": func(p *core.Program) { p.Entry.Checks[0].Args[2].Type = "uint32" },
		"missing check": func(p *core.Program) { p.Entry.Checks = nil },
		"changed index": func(p *core.Program) { p.Entry.Checks[0].Args[1] = &core.Expr{Op: "const", Type: "int", Value: "0"} },
		"slice contents": func(p *core.Program) {
			p.Results[2] = "[]uint16"
			p.Entry.Values[2] = &core.Expr{Op: "const", Type: "[]uint16", Value: "[1]"}
		},
		"oversized zero":     func(p *core.Program) { p.Results[2] = "[99999999]uint16"; p.Entry.Values[2].Type = p.Results[2] },
		"extra zero operand": func(p *core.Program) { p.Entry.Values[2].Args = []*core.Expr{p.Entry.Values[0]} },
		"slice update": func(p *core.Program) {
			p.Inputs = append(p.Inputs, "[]uint16")
			e := p.Entry.Checks[0]
			e.Type = "[]uint16"
			e.Args[0] = &core.Expr{Op: "arg", ID: 2, Type: e.Type}
			p.Entry.Values[1] = p.Entry.Values[0]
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
			mutate(&p)
			if core.Validate(&p) == nil {
				t.Fatal("accepted corrupted collection IR")
			}
		})
	}
}

func TestTypedSliceLoopBoundary(t *testing.T) {
	a := &core.Expr{Op: "arg", Type: "[]uint8"}
	i := &core.Expr{Op: "slot", Type: "int"}
	read := &core.Expr{Op: "read", Type: "uint8", Args: []*core.Expr{a, i}}
	p := &core.Program{
		Version: 3, Bits: 64, Inputs: []string{a.Type}, Slots: []string{"int"}, Results: []string{"uint8"},
		Entry: &core.Node{Kind: "next", Values: []*core.Expr{{Op: "const", Type: "int", Value: "0"}}},
		Step:  &core.Node{Kind: "return", Checks: []*core.Expr{read}, Values: []*core.Expr{read}},
	}
	if out, err := core.Eval(p, []core.Value{{Slice: []uint64{255}}}); err != nil || out[0].Word != 255 {
		t.Fatalf("%v %v", out, err)
	}
	if _, err := core.Eval(p, []core.Value{{Slice: []uint64{1, 256}}}); !errors.Is(err, core.ErrInvalid) {
		t.Fatalf("out of domain element: %v", err)
	}
	p.Step.Checks = nil
	if core.Validate(p) == nil {
		t.Fatal("accepted unchecked typed read")
	}
}
