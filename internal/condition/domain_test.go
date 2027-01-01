package condition

import (
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

func TestDomainReport(t *testing.T) {
	require := func(inputs []logic.Sort, nodes ...logic.Node) mc.Clause {
		t.Helper()
		o, err := logic.New(logic.Spec{Width: 64, Inputs: inputs, Nodes: nodes, Conclusion: uint32(len(nodes) - 1)})
		if err != nil {
			t.Fatal(err)
		}
		return mc.Clause{Kind: mc.Requires, Predicate: o}
	}
	equal := func(inputs []logic.Sort, i int, v uint64) mc.Clause {
		return require(inputs,
			logic.Node{Op: logic.Arg, Sort: inputs[i], Value: uint64(i)},
			logic.Node{Op: logic.Const, Sort: inputs[i], Value: v},
			logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{0, 1}})
	}
	mixed := []logic.Sort{logic.Bool, logic.BV8, logic.BV64}
	words := []logic.Sort{logic.BV64}
	bytes := []logic.Sort{logic.BV8, logic.BV8, logic.BV8}
	never := require(words, logic.Node{Op: logic.Const, Sort: logic.Bool})
	ensures := never
	ensures.Kind = mc.Ensures
	for _, tc := range []struct {
		name    string
		clauses []mc.Clause
		want    mc.Domain
		values  []uint64
	}{
		{"no requirements", []mc.Clause{ensures}, mc.Witnessed, nil},
		{"joint witness", []mc.Clause{equal(mixed, 0, 1), equal(mixed, 1, 255), ensures}, mc.Witnessed, []uint64{1, 255, 0}},
		{"finite contradiction", []mc.Clause{equal(mixed, 1, 255), equal(mixed, 1, 0)}, mc.Empty, nil},
		{"literal witness", []mc.Clause{equal(words, 0, 42)}, mc.Witnessed, []uint64{42}},
		{"constant false", []mc.Clause{equal(words, 0, 1), never}, mc.Empty, nil},
		{"sampled", []mc.Clause{equal(words, 0, 0), equal(words, 0, 1)}, mc.Unknown, nil},
		{"budget", []mc.Clause{equal(bytes, 0, 255), equal(bytes, 1, 255), equal(bytes, 2, 255)}, mc.Unknown, nil},
		{"different signatures", []mc.Clause{equal(mixed, 0, 0), never}, mc.Unknown, nil},
		{"missing predicate", []mc.Clause{{Kind: mc.Requires}}, mc.Unknown, nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			target := mc.Target{Package: "quota", Name: "Remaining"}
			got := domainReport(mc.Declaration{Target: target, Clauses: tc.clauses})
			if got.Target != target || got.Status != tc.want || !slices.Equal(got.Witness, tc.values) {
				t.Fatalf("got %+v, want %s %v", got, tc.want, tc.values)
			}
		})
	}
}
