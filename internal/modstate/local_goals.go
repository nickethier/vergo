package modstate

import (
	"fmt"
	"go/token"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// Inputs are [length, next index, range element]. Length is fixed and
// bounded by MaxInt. The unsigned counter starts at zero, advances on both
// back edges, and may equal length at exit. Marker invariants apply only
// to visited bodies, never to the exit or an empty range.
func (l *rangeModel) generate(target mc.Target) (StateCheck, error) {
	out := StateCheck{Version: StateVersion, Target: target}
	word := logic.BV64
	if l.width == 32 {
		word = logic.BV32
	}
	s := logic.Spec{Width: l.width, Inputs: []logic.Sort{word, word, logic.BV64}}
	add := func(n logic.Node) uint32 { s.Nodes = append(s.Nodes, n); return uint32(len(s.Nodes) - 1) }
	term := func(op logic.Op, t logic.Sort, args ...uint32) uint32 {
		return add(logic.Node{Op: op, Sort: t, Args: args})
	}
	test := func(op logic.Op, args ...uint32) uint32 { return term(op, logic.Bool, args...) }
	length := add(logic.Node{Op: logic.Arg, Sort: word})
	i := add(logic.Node{Op: logic.Arg, Sort: word, Value: 1})
	element := add(logic.Node{Op: logic.Arg, Sort: logic.BV64, Value: 2})
	zero := term(logic.Const, word)
	one := add(logic.Node{Op: logic.Const, Sort: word, Value: 1})
	maxInt := add(logic.Node{Op: logic.Const, Sort: word, Value: 1<<(l.width-1) - 1})
	valid := test(logic.Le, length, maxInt)
	header := test(logic.Le, i, length)
	entered := test(logic.Lt, i, length)
	next := term(logic.Add, word, i, one)
	holds := func(b bounds, x uint32) uint32 {
		var root uint32
		for _, part := range []bounds{nonnegative, atMostLength, belowLength} {
			if b&part == 0 {
				continue
			}
			var pred uint32
			switch part {
			case nonnegative:
				pred = test(logic.Le, zero, x)
			case atMostLength:
				pred = test(logic.Le, x, length)
			case belowLength:
				pred = test(logic.Lt, x, length)
			}
			if root == 0 {
				root = pred
			} else {
				root = test(logic.And, root, pred)
			}
		}
		return root
	}
	var err error
	emit := func(phase string, at token.Pos, goal uint32, assume ...uint32) {
		if err != nil {
			return
		}
		s.Assumptions = assume
		s.Conclusion = goal
		var claim *logic.Obligation
		claim, err = logic.New(s)
		if err != nil {
			return
		}
		origin := logic.Origin{Program: target.Package + "." + target.Name, Site: fmt.Sprintf("%s %s", phase, l.pkg.Fset.PositionFor(at, false))}
		out.Required = append(out.Required, logic.Located{Origin: origin, Claim: claim})
	}
	emit("header", l.loop.For, test(logic.Le, zero, length), valid)
	emit("initiation", l.invariantAt, holds(l.invariant, zero), valid, test(logic.Lt, zero, length))
	invariant := holds(l.invariant, i)
	emit("assert", l.assertAt, holds(l.assertion, i), valid, header, entered, invariant)
	emit("exit", l.loop.Body.Rbrace, test(logic.And, header, test(logic.Le, length, i)), valid, header, test(logic.Not, entered))
	advance := func(edge string, at token.Pos, guard ...uint32) {
		step := append([]uint32{valid, header, entered, invariant}, guard...)
		if edge == "fallthrough" {
			for _, c := range l.requires {
				check, e := iterationPredicate(&s, c.Predicate, element)
				if e != nil {
					err = e
					return
				}
				emit("call."+l.callee.Name.Name+"."+c.Label+"["+c.At.String()+"]", l.callAt, check, step...)
			}
		}
		emit(edge+".header", at, test(logic.Le, next, length), step...)
		emit(edge+".progress", at, test(logic.Lt, term(logic.Sub, word, length, next), term(logic.Sub, word, length, i)), step...)
		emit(edge+".preservation", l.invariantAt, holds(l.invariant, next), append(step, test(logic.Lt, next, length))...)
	}
	if l.continueAt.IsValid() {
		skip := test(logic.Eq, element, term(logic.Const, logic.BV64))
		advance("continue", l.continueAt, skip)
		advance("fallthrough", l.loop.Body.Rbrace, test(logic.Not, skip))
	} else {
		advance("fallthrough", l.loop.Body.Rbrace)
	}
	if err != nil {
		return StateCheck{}, err
	}
	if _, err := logic.NewClosure(out.Required); err != nil {
		return StateCheck{}, err
	}
	return out, nil
}
