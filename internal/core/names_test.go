package core

import (
	"slices"
	"strings"
	"testing"
)

// RestoreInputNames copies the Go parameter names that serialized IR leaves
// out. Tests use it to show that nothing else outside the IR affects a model.
func RestoreInputNames(restored, p *Program) {
	restored.locations.params = p.locations.params
	for i, q := range p.Callees {
		RestoreInputNames(restored.Callees[i], q)
	}
}

// ClearInputNames selects the positional names x0, x1 and so on. Mutation
// tests that edit the generated text use it to stay independent of naming.
func ClearInputNames(p *Program) *Program {
	p.locations.params = nil
	for _, q := range p.Callees {
		ClearInputNames(q)
	}
	return p
}

func TestChooseNames(t *testing.T) {
	for _, tc := range []struct {
		name                   string
		source, defaults, want []string
		text                   string
	}{
		{"go names", []string{"paid", "req"}, []string{"x", "y"}, []string{"paid", "req"}, ""},
		{"unnamed", []string{"", "n"}, []string{"x", "y"}, []string{"x", "n"}, ""},
		{"swapped defaults", []string{"y", ""}, []string{"x", "y"}, []string{"y", "y_"}, ""},
		{"keyword", []string{"end", "end_"}, []string{"x", "y"}, []string{"end_", "end__"}, ""},
		{"definition", []string{"block1"}, []string{"x"}, []string{"block1_"}, "block1 vergoInput0"},
		{"pattern", []string{"r"}, []string{"x"}, []string{"r_"}, "| .done r => some r"},
		{"projection", []string{"length"}, []string{"x"}, []string{"length"}, "vergoInput0.length"},
		{"closed lambda", []string{"a", "b"}, []string{"x", "y"}, []string{"a", "b"}, "((fun a b : Nat => decide (a < b)) vergoInput0 vergoInput1)"},
		{"free in lambda", []string{"decide"}, []string{"x"}, []string{"decide_"}, "(fun a : Nat => decide (a < 1)) vergoInput0"},
		{"capturing lambda", []string{"a"}, []string{"x"}, []string{"a_"}, "(fun a : Nat => a + vergoInput0)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if got := chooseNames(tc.source, tc.defaults, takenNames(tc.text)); !slices.Equal(got, tc.want) {
				t.Fatalf("got %v, want %v", got, tc.want)
			}
		})
	}
}

func TestGoInputNames(t *testing.T) {
	for _, tc := range []struct {
		name           string
		program        Program
		params, inputs []string
	}{
		{"direct", Program{Inputs: []string{"uint64", "bool"}}, []string{"n", "ok"}, []string{"n", "ok"}},
		{"blank and unicode", Program{Inputs: []string{"uint64", "bool"}}, []string{"_", "é"}, []string{"", ""}},
		{"captures", Program{Inputs: []string{"uint64", "bool"}}, []string{"n"}, []string{"n", ""}},
		{"decoded", Program{Inputs: []string{"uint64"}}, nil, []string{""}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tc.program.Version = wireVersion(valueIR)
			tc.program.locations.params = tc.params
			if got := tc.program.goInputs(); !slices.Equal(got, tc.inputs) {
				t.Fatalf("got %v, want %v", got, tc.inputs)
			}
		})
	}
}

// Each parameter here collides with a name the renderer also needs. The Lean
// oracles in this package cover the ordinary fixtures.
func TestRenderedGoNames(t *testing.T) {
	dir := t.TempDir()
	writeNamesModule(t, dir)
	for _, tc := range []struct{ fn, declaration string }{
		{"Refund", "def implementation (paid refunded req : Nat) : Bool"},
		{"Blank", "def implementation (x n : Nat) : Nat"},
		{"Count", "def implementation (s : List (BitVec 8)) (end_ : BitVec 8) (fuel : Nat) : Step"},
		{"Fuel", "def implementation (fuel_ step_ : BitVec 64) (fuel : Nat) : Step"},
		{"Sum", "def implementation (vals ys : List Nat) (key : Nat) : Step"},
		{"Find", "def implementation (ys_ ys : List Nat) (acc_ : Nat) : Step"},
		{"Set", "def implementation (p_id : BitVec 64) (p : GoRecords.«Pair») (n : BitVec 64) : Vergo.Outcome (GoRecords.«Pair»)"},
		{"Pair.Less", "def implementation (p : GoRecords.«Pair») (max : BitVec 64) : Bool"},
	} {
		t.Run(tc.fn, func(t *testing.T) {
			p, err := Load(dir, ".", tc.fn)
			if err != nil {
				t.Fatal(err)
			}
			model, abi, err := RenderWithInterface(p, "auto")
			if err != nil {
				t.Fatal(err)
			}
			if abi.Declaration != tc.declaration {
				t.Errorf("got %s\nwant %s", abi.Declaration, tc.declaration)
			}
			if strings.Contains(model, "vergoInput") {
				t.Error("placeholder left in the model")
			}
			checkNamesLean(t, model)
		})
	}
}
