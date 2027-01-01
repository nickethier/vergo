package leanengine

import (
	"bytes"
	"errors"
	"fmt"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/branch"
	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/logic"
)

// Check the actual rendered terms as one audited declaration so failure
// to reconstruct a branch cannot be hidden by a second proof search.
func TestBranchTerms(t *testing.T) {
	ctx := t.Context()
	var src strings.Builder
	var targets, terms []string
	probe := func(s logic.Spec) {
		t.Helper()
		o, err := logic.New(s)
		if err != nil {
			t.Fatal(err)
		}
		result, err := (branch.Calculus{}).Search(ctx, o)
		if err != nil || result.Proof == nil {
			t.Fatal(err, s)
		}
		wire := result.Proof
		rendered, err := renderBranch(ctx, o, wire)
		if err != nil {
			t.Fatal(err, s)
		}
		for i := range wire {
			bad := bytes.Clone(wire)
			bad[i] ^= 0xff
			if _, err := renderBranch(ctx, o, bad); !errors.Is(err, ErrReplay) {
				t.Fatal("invalid branch record", i, err)
			}
			if _, err := renderBranch(ctx, o, wire[:i]); !errors.Is(err, ErrReplay) {
				t.Fatal("truncation", i, err)
			}
		}
		if _, err := renderBranch(ctx, o, append(wire, wire...)); !errors.Is(err, ErrReplay) {
			t.Fatal("trailing proof")
		}
		target, term, ok := strings.Cut(rendered, "\t")
		if !ok || term == script {
			t.Fatal("missing exact replay", rendered)
		}
		targets = append(targets, "("+target+")")
		name := fmt.Sprintf("case%d", len(terms))
		fmt.Fprintf(&src, "theorem %s : %s := %s\n", name, target, term)
		terms = append(terms, name)
	}
	for _, w := range []logic.Sort{logic.I8, logic.I64, logic.BV8, logic.BV64} {
		for _, cmp := range []logic.Op{logic.Le, logic.Lt} {
			other := logic.Le
			if cmp == logic.Le {
				other = logic.Lt
			}
			probe(logic.Spec{Width: 64, Inputs: []logic.Sort{w, w}, Nodes: []logic.Node{
				{Op: logic.Arg, Sort: w}, {Op: logic.Arg, Sort: w, Value: 1},
				{Op: cmp, Sort: logic.Bool, Args: []uint32{0, 1}},
				{Op: logic.Le, Sort: logic.Bool, Args: []uint32{0, 1}},
				{Op: other, Sort: logic.Bool, Args: []uint32{1, 0}},
				{Op: logic.Ite, Sort: logic.Bool, Args: []uint32{2, 3, 4}},
			}, Conclusion: 5})
		}
		if !w.Signed() {
			probe(logic.Spec{Width: 64, Inputs: []logic.Sort{w, w}, Nodes: []logic.Node{
				{Op: logic.Arg, Sort: w}, {Op: logic.Arg, Sort: w, Value: 1},
				{Op: logic.Const, Sort: w, Value: uint64(1)<<w.Bits() - 1},
				{Op: logic.Sub, Sort: w, Args: []uint32{2, 0}},
				{Op: logic.Le, Sort: logic.Bool, Args: []uint32{1, 3}},
				{Op: logic.Add, Sort: w, Args: []uint32{0, 1}},
				{Op: logic.Le, Sort: logic.Bool, Args: []uint32{0, 5}},
			}, Conclusion: 6, Assumptions: []uint32{4}})
		}
	}
	if _, err := exec.LookPath(lean.Command()); err != nil {
		t.Log("Lean unavailable")
		return
	}
	fmt.Fprintf(&src, "theorem checked : %s := ⟨%s⟩\n#print axioms checked\n", strings.Join(targets, " ∧ "), strings.Join(terms, ", "))
	if _, out, err := check.Run(src.String()); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
