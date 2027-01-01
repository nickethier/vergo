// Package testcases supplies hand-written v1 fixtures shared by the native
// checker and Lean replay tests. Neither proof search nor a checker computes
// the expected outcomes.
package testcases

import (
	"encoding/binary"

	"github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/logic"
)

type Case struct {
	Name  string
	Goal  *logic.Obligation
	Wire  []byte
	Valid bool
}

func Inverse(word logic.Sort) logic.Spec {
	return logic.Spec{
		Width: 64, Inputs: []logic.Sort{word, word},
		Nodes: []logic.Node{
			{Op: logic.Arg, Sort: word},
			{Op: logic.Arg, Sort: word, Value: 1},
			{Op: logic.Add, Sort: word, Args: []uint32{0, 1}},
			{Op: logic.Sub, Sort: word, Args: []uint32{2, 1}},
			{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{3, 0}},
		}, Conclusion: 4,
	}
}

func flip() logic.Spec {
	return logic.Spec{
		Width: 64, Inputs: []logic.Sort{logic.Bool},
		Nodes: []logic.Node{
			{Op: logic.Arg, Sort: logic.Bool},
			{Op: logic.Not, Sort: logic.Bool, Args: []uint32{0}},
			{Op: logic.Not, Sort: logic.Bool, Args: []uint32{1}},
			{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{2, 0}},
		}, Conclusion: 3,
	}
}

func Step(tag byte, operands ...uint32) []byte {
	b := []byte{tag}
	for _, n := range operands {
		b = binary.BigEndian.AppendUint32(b, n)
	}
	return b
}

func Header(o *logic.Obligation, count uint32) []byte {
	b := binary.BigEndian.AppendUint32([]byte(format.Domain), format.Version)
	id := o.ID()
	return binary.BigEndian.AppendUint32(append(b, id[:]...), count)
}

func Proof(o *logic.Obligation, steps ...[]byte) []byte {
	b := Header(o, uint32(len(steps)))
	for _, s := range steps {
		b = append(b, s...)
	}
	return b
}

// Chain proves the inverse goal with at least four steps. Reusing the
// same premise twice generates exponentially many paths through the DAG.
func Chain(o *logic.Obligation, count uint32) []byte {
	if count < 4 {
		panic("inverse chain needs at least four steps")
	}
	b := Header(o, count)
	b = append(b, Step(format.Refl, 0)...)
	for i := uint32(1); i < count-3; i++ {
		b = append(b, format.Trans)
		b = binary.BigEndian.AppendUint32(b, i-1)
		b = binary.BigEndian.AppendUint32(b, i-1)
	}
	b = append(b, Step(format.Cancel, 3)...)
	b = append(b, Step(format.Trans, count-3, count-4)...)
	return append(b, Step(format.EqTrue, 4, count-2)...)
}

func goal(s logic.Spec) *logic.Obligation {
	o, err := logic.New(s)
	if err != nil {
		panic(err)
	}
	return o
}

// Cases covers each inference rule, shared premises and context binding.
// Only the certificate may be malformed. Every expected goal is valid.
func Cases() []Case {
	o := goal(Inverse(logic.BV8))
	wide := goal(Inverse(logic.BV64))
	f := goal(flip())
	s := flip()
	s.Assumptions = []uint32{1, 3}
	h := goal(s)
	s = Inverse(logic.BV8)
	s.Nodes[3].Args[1] = 0 // (x+y)-x, still well-typed
	badCancel := goal(s)
	s = Inverse(logic.BV8)
	s.Nodes[2].Op = logic.Sub
	badAdd := goal(s)
	s = Inverse(logic.BV8)
	s.Nodes[4].Op = logic.Le
	badEq := goal(s)
	// The expected conclusion is x == y. A derivation of the honest
	// cancellation equality elsewhere in the same DAG is insufficient.
	s = Inverse(logic.BV8)
	s.Assumptions = []uint32{4}
	s.Nodes = append(s.Nodes, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{0, 1}})
	s.Conclusion = 5
	wrongGoal := goal(s)
	s = flip()
	s.Nodes[3].Args[0] = 1 // !x == x
	oneNot := goal(s)

	width, dep, hyp := o.Spec(), o.Spec(), o.Spec()
	width.Width = 32
	dep.Dependencies = []logic.ID{{1}}
	hyp.Assumptions = []uint32{4}
	assumed, dependent := goal(hyp), goal(dep)
	cancel := Step(format.Cancel, 3)
	finish := Step(format.EqTrue, 4, 0)
	assume := Step(format.Assume, 1)
	// Derive 3=0, 0=3, 3=3, 3=0, 0=0, 3=0. The first premise is shared.
	shared := Proof(o, cancel, Step(format.Symm, 0), Step(format.Trans, 0, 1),
		Step(format.Trans, 2, 0), Step(format.Refl, 0), Step(format.Trans, 3, 4), Step(format.EqTrue, 4, 5))
	return []Case{
		{"inverse", o, Proof(o, cancel, finish), true},
		{"inverse64", wide, Proof(wide, cancel, finish), true},
		{"shared premises", o, shared, true},
		{"double negation", f, Proof(f, Step(format.DoubleNot, 2), Step(format.EqTrue, 3, 0)), true},
		{"second assumption", h, Proof(h, assume), true},
		{"first assumption", assumed, Proof(assumed, Step(format.Assume, 0)), true},
		{"dependent", dependent, Proof(dependent, cancel, finish), true},

		{"outside scope", o, Proof(o, Step(format.Assume, 0)), false},
		{"wrong hypothesis", h, Proof(h, Step(format.Assume, 0)), false},
		{"node as hypothesis", h, Proof(h, Step(format.Assume, 3)), false},
		{"holds as equality", h, Proof(h, assume, Step(format.Symm, 0)), false},
		{"refl out of range", o, Proof(o, Step(format.Refl, ^uint32(0)), finish), false},
		{"equality as holds", o, Proof(o, Step(format.Refl, 4)), false},
		{"self reference", o, Proof(o, Step(format.Symm, 0), finish), false},
		{"future premise", o, Proof(o, Step(format.Trans, 1, 1), cancel, finish), false},
		{"mismatched middle", o, Proof(o, cancel, Step(format.Trans, 0, 0), Step(format.EqTrue, 4, 1)), false},
		{"reversed order", o, Proof(o, cancel, Step(format.Refl, 0), Step(format.Trans, 1, 0), Step(format.EqTrue, 4, 2)), false},
		{"single negation", oneNot, Proof(oneNot, Step(format.DoubleNot, 1), Step(format.EqTrue, 2, 0)), false},
		{"wrong doubleNot node", f, Proof(f, Step(format.DoubleNot, 0), Step(format.EqTrue, 3, 0)), false},
		{"wrong subtrahend", badCancel, Proof(badCancel, cancel, finish), false},
		{"wrong add", badAdd, Proof(badAdd, cancel, finish), false},
		{"wrong sub", o, Proof(o, Step(format.Cancel, 2), finish), false},
		{"wrong equality", o, Proof(o, Step(format.Refl, 0), finish), false},
		{"wrong orientation", o, Proof(o, cancel, Step(format.Symm, 0), Step(format.EqTrue, 4, 1)), false},
		{"comparison as eq", badEq, Proof(badEq, cancel, finish), false},
		{"wrong final node", wrongGoal, Proof(wrongGoal, cancel, finish), false},
		{"unused subproof", o, Proof(o, cancel, Step(format.Symm, 0), cancel, Step(format.EqTrue, 4, 2)), false},
		{"unknown tag", o, Proof(o, Step(255, 3), finish), false},

		// The proof bytes here still bind the original context.
		{"target width", goal(width), Proof(o, cancel, finish), false},
		{"added dependency", dependent, Proof(o, cancel, finish), false},
		{"added assumption", assumed, Proof(o, cancel, finish), false},
		{"word width", wide, Proof(o, cancel, finish), false},
		{"different goal", f, Proof(o, cancel, finish), false},
		{"removed assumption", o, Proof(assumed, Step(format.Assume, 0)), false},
		{"dependency as assumption", dependent, Proof(dependent, Step(format.Assume, 0)), false},
	}
}
