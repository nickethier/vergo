package testcases

import (
	"encoding/binary"

	"github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/logic"
)

// ExtendedProof sets the v2 header even for intentionally malformed tests.
func ExtendedProof(o *logic.Obligation, steps ...[]byte) []byte {
	b := Proof(o, steps...)
	binary.BigEndian.PutUint32(b[len(format.Domain):], format.ExtendedVersion)
	return b
}

// ExtendedCases exercises the new inferences without relying on the
// producer. Canonical indices follow assumptions then conclusion.
func ExtendedCases() []Case {
	// x + 0 = x
	s := logic.Spec{Width: 64, Inputs: []logic.Sort{logic.BV8}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.BV8},
		{Op: logic.Const, Sort: logic.BV8},
		{Op: logic.Add, Sort: logic.BV8, Args: []uint32{0, 1}},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{2, 0}},
	}, Conclusion: 3}
	id := goal(s)
	s.Nodes[1].Value = 1
	nonzero := goal(s)
	// 255 + 1 = 0
	s.Inputs = nil
	s.Nodes[0] = logic.Node{Op: logic.Const, Sort: logic.BV8, Value: 255}
	s.Nodes = append(s.Nodes[:3], logic.Node{Op: logic.Const, Sort: logic.BV8}, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{2, 3}})
	s.Conclusion = 4
	folded := goal(s)
	s.Nodes[3].Value = 2
	incorrect := goal(s)
	// x = y implies x - 1 = y - 1
	s = logic.Spec{Width: 64, Inputs: []logic.Sort{logic.BV64, logic.BV64}, Nodes: []logic.Node{
		{Op: logic.Arg, Sort: logic.BV64},
		{Op: logic.Arg, Sort: logic.BV64, Value: 1},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{0, 1}},
		{Op: logic.Const, Sort: logic.BV64, Value: 1},
		{Op: logic.Sub, Sort: logic.BV64, Args: []uint32{0, 3}},
		{Op: logic.Sub, Sort: logic.BV64, Args: []uint32{1, 3}},
		{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{4, 5}},
	}, Assumptions: []uint32{2}, Conclusion: 6}
	sub := goal(s)
	s.Nodes[5].Op = logic.Add
	altered := goal(s)
	s.Nodes[5].Op = logic.Sub
	s.Nodes[5].Args[1] = 1
	two := goal(s)
	identity, finish := Step(format.Identity, 2), Step(format.EqTrue, 3, 0)
	fold, eq := Step(format.Fold, 2, 3), Step(format.EqTrue, 4, 0)
	hyp, congr, end := Step(format.HypEq, 0), Step(format.Congr, 4, 5), Step(format.EqTrue, 6, 1)
	inv := goal(Inverse(logic.BV8))
	return []Case{
		{"add zero", id, ExtendedProof(id, identity, finish), true},
		{"fold wrapped addition", folded, ExtendedProof(folded, fold, eq), true},
		{"substitute hypothesis", sub, ExtendedProof(sub, hyp, congr, end), true},
		{"extension under v1", id, Proof(id, identity, finish), false},
		{"v1 steps under v2", inv, ExtendedProof(inv, Step(format.Cancel, 3), eq), false},
		{"nonzero", nonzero, ExtendedProof(nonzero, identity, finish), false},
		{"wrong literal", incorrect, ExtendedProof(incorrect, fold, eq), false},
		{"nonliteral", id, ExtendedProof(id, Step(format.Fold, 2, 0), finish), false},
		{"wrong hypothesis index", sub, ExtendedProof(sub, Step(format.HypEq, 1), congr, end), false},
		{"different operators", altered, ExtendedProof(altered, hyp, congr, end), false},
		{"two differences", two, ExtendedProof(two, hyp, congr, end), false},
		{"wrong direction", sub, ExtendedProof(sub, hyp, Step(format.Symm, 0), congr, Step(format.EqTrue, 6, 2)), false},
		{"missing premise", sub, ExtendedProof(sub, congr, Step(format.EqTrue, 6, 0)), false},
		{"holds premise", sub, ExtendedProof(sub, Step(format.Assume, 0), congr, end), false},
		{"bad operand", sub, ExtendedProof(sub, hyp, Step(format.Congr, 4, ^uint32(0)), end), false},
	}
}
