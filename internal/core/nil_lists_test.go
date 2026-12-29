package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const nilsFixture = "../hunt/testdata/nillists"

// Package hunt compares the functions that Vergo accepts here with compiled Go.
func TestNilListUses(t *testing.T) {
	for name, want := range map[string]string{
		"Lengths":   "",
		"Map":       "",
		"Calls":     "",
		"Extend":    "",
		"Small":     "",
		"Fill":      "",
		"Boxes":     "",
		"Parse":     "",
		"AppendNil": "cannot tell from an empty",
		"Drain":     "cannot tell from an empty",
		"Alternate": "cannot tell from an empty",
		"Keep":      "cannot tell from an empty",
		"Reset":     "cannot tell from an empty",
	} {
		_, err := core.Load(nilsFixture, ".", name)
		if (err == nil) != (want == "") || err != nil && !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Only a model that tells nil from empty says so. Lean contracts cannot use one.
func TestNilListAssumption(t *testing.T) {
	for name, want := range map[string]bool{"List": true, "Map": true, "Fill": true, "Plain": false} {
		dir := nilsFixture
		if name == "Plain" {
			dir = writeFixture(t, map[string]string{
				"go.mod":   "module example.com/plain\n\ngo 1.26\n",
				"plain.go": "package plain\n\nfunc Plain(xs []int) bool { return len(xs) == 0 }\n",
			})
		}
		p := evalLoad(t, dir, ".", name)
		if got := core.ModelAssumptions([]*core.Program{p})[core.NilListsAssumptionKey] != ""; got != want {
			t.Errorf("%s names the assumption: %v", name, got)
		}
		if err := core.OnlyForRules([]*core.Program{p}); (err != nil) != want {
			t.Errorf("%s in a Lean contract: %v", name, err)
		}
	}
}

// Validate must reject serialized IR that mixes a list with one that can be nil.
func TestNilListBoundary(t *testing.T) {
	for name, change := range map[string]func(*core.Program, string){
		"argument as items": func(p *core.Program, id string) {
			*p.Entry = core.Node{Kind: "return", Values: []*core.Expr{{Op: "len", Type: "int", Args: []*core.Expr{{Op: "arg", Type: id}}}}}
			p.Results = []string{"int"}
		},
		"plain parameter": func(p *core.Program, id string) {
			p.Inputs[0] = p.Records[id].Fields[1].Type
		},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, nilsFixture, ".", "List"))
			id := p.Inputs[0]
			if _, ok := p.NilPair(id); !ok {
				t.Fatalf("parameter has type %s", id)
			}
			change(p, id)
			if err := core.Validate(p); err == nil {
				t.Fatal("accepted")
			}
		})
	}
}
