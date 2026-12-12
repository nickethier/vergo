package ir

import (
	"errors"
	"math"
	"testing"
)

// The join precedes both branches in storage order. ID 5 only dominates
// the true predecessor, so its value must cross the join via a parameter.
func diamond() *Program {
	return &Program{
		Version: Version, Inputs: []string{"uint64", "uint64", "bool"}, Result: "uint64",
		Blocks: []Block{
			{Term: Term{Kind: "if", Value: 2, Edges: []Edge{{Target: 2}, {Target: 3}}}},
			{Params: []Param{{ID: 4, Type: "uint64"}}, Term: Term{Kind: "return", Value: 4}},
			{Ops: []Op{{ID: 5, Type: "uint64", Kind: "/", Args: []int{0, 1}}},
				Term: Term{Kind: "jump", Edges: []Edge{{Target: 1, Args: []int{5}}}}},
			{Term: Term{Kind: "jump", Edges: []Edge{{Target: 1, Args: []int{0}}}}},
		},
	}
}

func TestConditionalEvaluation(t *testing.T) {
	p := diamond()
	for _, tc := range []struct {
		in   []uint64
		want uint64
		err  error
	}{
		{[]uint64{11, 2, 1}, 5, nil},
		{[]uint64{11, 0, 0}, 11, nil},
		{[]uint64{11, 0, 1}, 0, ErrDivideByZero},
	} {
		got, err := Eval(p, tc.in)
		if !errors.Is(err, tc.err) || got != tc.want {
			t.Fatalf("%v: got %d, %v", tc.in, got, err)
		}
	}
	for _, in := range [][]uint64{nil, {1, 2, 3}, {1, 2, 1, 0}} {
		if _, err := Eval(p, in); err == nil {
			t.Errorf("accepted %v", in)
		}
	}
}

func TestParallelEdges(t *testing.T) {
	p := diamond()
	p.Blocks = p.Blocks[:2]
	p.Blocks[0].Term.Edges = []Edge{{Target: 1, Args: []int{0, 1}}, {Target: 1, Args: []int{1, 0}}}
	p.Blocks[1].Params = append(p.Blocks[1].Params, Param{ID: math.MaxInt, Type: "uint64"})
	p.Blocks[1].Ops = []Op{{ID: 3, Type: "uint64", Kind: "-", Args: []int{4, math.MaxInt}}}
	p.Blocks[1].Term.Value = 3
	for cond, want := range []uint64{math.MaxUint64, 1} {
		got, err := Eval(p, []uint64{2, 1, uint64(cond)})
		if err != nil || got != want {
			t.Fatalf("cond=%d: got %d, %v", cond, got, err)
		}
	}
}

func TestScalarOps(t *testing.T) {
	const max = math.MaxUint64
	for _, tc := range []struct {
		kind, typ  string
		x, y, want uint64
	}{
		{"+", "uint64", max, 1, 0},
		{"-", "uint64", 0, 1, max},
		{"*", "uint64", max, 2, max - 1},
		{"/", "uint64", 11, 3, 3},
		{"%", "uint64", 11, 3, 2},
		{"==", "bool", 1, 1, 1},
		{"!=", "bool", 2, 1, 1},
		{"<", "bool", max, 0, 0},
		{"<=", "bool", 2, 2, 1},
		{">", "bool", max, 0, 1},
		{">=", "bool", 1, 2, 0},
	} {
		p := &Program{Version: Version, Inputs: []string{"uint64", "uint64"}, Result: tc.typ,
			Blocks: []Block{{Ops: []Op{{ID: 2, Kind: tc.kind, Type: tc.typ, Args: []int{0, 1}}}, Term: Term{Kind: "return", Value: 2}}}}
		got, err := Eval(p, []uint64{tc.x, tc.y})
		if err != nil || got != tc.want {
			t.Errorf("%s: got %d, %v", tc.kind, got, err)
		}
		if tc.kind == "/" || tc.kind == "%" {
			if _, err := Eval(p, []uint64{0, 0}); !errors.Is(err, ErrDivideByZero) {
				t.Errorf("%s: %v", tc.kind, err)
			}
		}
	}
}

func TestConstants(t *testing.T) {
	p := &Program{Version: Version, Result: "bool", Blocks: []Block{{
		Ops: []Op{
			{ID: 0, Kind: "const", Type: "bool", Value: "true"},
			{ID: 1, Kind: "const", Type: "bool", Value: "false"},
			{ID: 2, Kind: "!", Type: "bool", Args: []int{1}},
			{ID: 3, Kind: "==", Type: "bool", Args: []int{0, 2}},
		}, Term: Term{Kind: "return", Value: 3},
	}}}
	if got, err := Eval(p, nil); err != nil || got != 1 {
		t.Fatal(got, err)
	}
	for _, value := range []string{"True", "FALSE", "1", "0", "", "t"} {
		p.Blocks[0].Ops[0].Value = value
		if Validate(p) == nil {
			t.Errorf("accepted bool %q", value)
		}
	}
	p.Result = "uint64"
	p.Blocks[0].Term.Value = 0
	p.Blocks[0].Ops = []Op{{ID: 0, Kind: "const", Type: "uint64", Value: "18446744073709551615"}}
	if got, err := Eval(p, nil); err != nil || got != math.MaxUint64 {
		t.Fatal(got, err)
	}
	for _, value := range []string{"18446744073709551616", "-1", "+2", "010", "0xff", "0 ", "", "1_0"} {
		p.Blocks[0].Ops[0].Value = value
		if Validate(p) == nil {
			t.Errorf("accepted uint64 %q", value)
		}
	}
}
