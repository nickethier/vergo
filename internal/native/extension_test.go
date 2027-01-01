package native

import (
	"bytes"
	"context"
	"errors"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/certificate/testcases"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
)

func TestExtensionVectors(t *testing.T) {
	for _, tc := range testcases.ExtendedCases() {
		if !tc.Valid {
			continue
		}
		t.Run(tc.Name, func(t *testing.T) {
			a := exercise(t, request(tc.Name, tc.Goal), engine.Candidate)
			if !bytes.Equal(a.Artifact.Bytes, tc.Wire) {
				t.Fatalf("unexpected derivation %x", a.Artifact.Bytes)
			}
		})
	}
}

func TestLiteralOperations(t *testing.T) {
	for _, tc := range []struct {
		op            logic.Op
		input, result logic.Sort
		a, b, want    uint64
	}{
		{logic.Add, logic.BV8, logic.BV8, 255, 1, 0},
		{logic.Add, logic.BV64, logic.BV64, ^uint64(0), 2, 1},
		{logic.Sub, logic.BV8, logic.BV8, 0, 1, 255},
		{logic.Sub, logic.BV64, logic.BV64, 0, 1, ^uint64(0)},
		{logic.Lt, logic.BV64, logic.Bool, ^uint64(0), 5, 0},
		{logic.Le, logic.BV8, logic.Bool, 128, 128, 1},
		{logic.Eq, logic.Bool, logic.Bool, 0, 1, 0},
		{logic.Not, logic.Bool, logic.Bool, 1, 0, 0},
		{logic.Ite, logic.BV64, logic.BV64, 9, 23, 23},
	} {
		s := logic.Spec{Width: 64}
		literal := func(sort logic.Sort, v uint64) uint32 {
			s.Nodes = append(s.Nodes, logic.Node{Op: logic.Const, Sort: sort, Value: v})
			return uint32(len(s.Nodes) - 1)
		}
		args := []uint32{literal(tc.input, tc.a)}
		if tc.op != logic.Not {
			args = append(args, literal(tc.input, tc.b))
		}
		if tc.op == logic.Ite {
			args = append([]uint32{literal(logic.Bool, 0)}, args...)
		}
		i := uint32(len(s.Nodes))
		s.Nodes = append(s.Nodes, logic.Node{Op: tc.op, Sort: tc.result, Args: args})
		j := literal(tc.result, tc.want)
		s.Conclusion = j + 1
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{i, j}})
		exercise(t, request("fold", goal(t, s)), engine.Candidate)
		s.Nodes[j].Value ^= 1
		exercise(t, request("false", goal(t, s)), engine.Witness)
	}
}

func TestNestedSubstitution(t *testing.T) {
	// y=x, z=y imply (0 + x) - 0 + 1 = z + 1. Embed that
	// substitution inside a noncommutative operator as well.
	s := logic.Spec{Width: 64, Inputs: []logic.Sort{logic.BV8, logic.BV8, logic.BV8},
		Nodes: []logic.Node{
			{Op: logic.Arg, Sort: logic.BV8},
			{Op: logic.Arg, Sort: logic.BV8, Value: 1},
			{Op: logic.Arg, Sort: logic.BV8, Value: 2},
			{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{1, 0}},
			{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{2, 1}},
			{Op: logic.Const, Sort: logic.BV8},
			{Op: logic.Const, Sort: logic.BV8, Value: 1},
			{Op: logic.Add, Sort: logic.BV8, Args: []uint32{5, 0}},
			{Op: logic.Sub, Sort: logic.BV8, Args: []uint32{7, 5}},
			{Op: logic.Add, Sort: logic.BV8, Args: []uint32{8, 6}},
			{Op: logic.Add, Sort: logic.BV8, Args: []uint32{2, 6}},
			{Op: logic.Sub, Sort: logic.BV8, Args: []uint32{6, 9}},
			{Op: logic.Sub, Sort: logic.BV8, Args: []uint32{6, 10}},
			{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{11, 12}},
		}, Assumptions: []uint32{3, 4}, Conclusion: 13}
	a := exercise(t, request("nested", goal(t, s)), engine.Candidate)
	s.Assumptions = nil
	naked := goal(t, s)
	exercise(t, request("without premises", naked), engine.Unknown)
	if _, err := certificate.Check(t.Context(), naked, a.Artifact.Bytes); !errors.Is(err, certificate.ErrInvalid) {
		t.Fatal("accepted stale assumptions")
	}
	// 0-x = x fails at x=1.
	s.Nodes[7].Op = logic.Sub
	s.Nodes[13].Args = []uint32{7, 0}
	exercise(t, request("reversed subtraction", goal(t, s)), engine.Witness)
}

func TestExtendedLimits(t *testing.T) {
	// A chain of n zero additions would require 2n steps with transitivity.
	s := logic.Spec{Width: 32, Inputs: []logic.Sort{logic.BV64}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.BV64}, {Op: logic.Const, Sort: logic.BV64},
	}}
	var last uint32
	for range format.MaxSteps/2 + 1 {
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Add, Sort: logic.BV64, Args: []uint32{last, 1}})
		last = uint32(len(s.Nodes) - 1)
	}
	s.Conclusion = last + 1
	s.Nodes = append(s.Nodes, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{last, 0}})
	r := request("exhaustion", goal(t, s))
	r.Budget = 30 * time.Second
	exercise(t, r, engine.Unknown)
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := new(proof).extended(ctx, r.Goal.Spec()); !errors.Is(err, context.Canceled) {
		t.Fatal(err)
	}
}
