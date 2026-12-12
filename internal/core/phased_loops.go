package core

import (
	"fmt"
	"maps"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

type phasedLoops struct {
	initial, repeated nestedLoops
	initialLimit      ssa.Value
}

func (p *phasedLoops) at(b *ssa.BasicBlock) *nestedLoop {
	for _, loop := range []*nestedLoop{&p.initial.outer, &p.initial.inner, &p.repeated.outer, &p.repeated.inner} {
		if loop.header == b {
			return loop
		}
	}
	return nil
}

func (l *lowering) findPhasedLoops(headers []*ssa.BasicBlock) error {
	// Each header dominates the next. The first two loops exit into later
	// phases, and only the final two share a natural loop.
	ordered := make([]*ssa.BasicBlock, 0, len(headers))
	for _, b := range l.f.DomPreorder() {
		if slices.Contains(headers, b) {
			ordered = append(ordered, b)
		}
	}
	if len(ordered) != len(headers) {
		return l.fail(headers[0].Instrs[0], "unreachable loop phase")
	}
	headers = ordered
	for i := 1; i < len(headers); i++ {
		if !headers[i-1].Dominates(headers[i]) {
			return l.fail(headers[i].Instrs[0], "loop phases must follow dominance order")
		}
	}
	first, firstBlocks, err := l.naturalLoop(headers[0], 1)
	if err != nil {
		return err
	}
	second, secondBlocks, err := l.naturalLoop(headers[1], 1)
	if err != nil {
		return err
	}
	for _, later := range headers[1:] {
		if firstBlocks[later] || later != second.header && secondBlocks[later] {
			return l.fail(later.Instrs[0], "expected two sequential loops before a nested loop pair")
		}
	}
	repeated, err := l.nestedPair(headers[2], headers[3])
	if err != nil {
		return err
	}
	if len(repeated.outer.phis) != 2 {
		return l.fail(repeated.outer.phis[0], "expected two cursors in repeated outer loop")
	}
	limit, err := l.initialLoopLimit(first.header, second)
	if err != nil {
		return err
	}
	l.header = first.header
	l.phased = &phasedLoops{
		initial: nestedLoops{outer: first, inner: second}, repeated: repeated, initialLimit: limit,
	}
	l.p.Slots = []string{"bool", "bool", "int", "int", "[]uint64"}
	return nil
}

func (l *lowering) initialLoopLimit(first *ssa.BasicBlock, second nestedLoop) (ssa.Value, error) {
	// The second cursor starts from a value available before the first loop.
	// Pass it through the first phase to preserve the entry computation.
	phi := second.phis[0]
	var limit ssa.Value
	for i, pred := range second.header.Preds {
		if second.header.Dominates(pred) {
			continue
		}
		value := phi.Edges[i]
		if limit != nil && limit != value {
			return nil, l.fail(phi, "initial second cursor must have a common incoming value")
		}
		limit = value
	}
	if inst, ok := limit.(ssa.Instruction); ok && (inst.Block() == first || !inst.Block().Dominates(first)) {
		return nil, l.fail(phi, "initial second cursor must be defined before first loop")
	}
	return limit, nil
}

func (l *lowering) phasedStep(args bindings) (*Node, error) {
	p := l.phased
	args[nil] = &Expr{Op: "slot", Type: "[]uint64", ID: 4}
	firstCursor := &Expr{Op: "slot", Type: "int", ID: 2}
	secondCursor := &Expr{Op: "slot", Type: "int", ID: 3}
	trees := make([]*Node, 0, 4)
	for _, pair := range []*nestedLoops{&p.initial, &p.repeated} {
		for _, loop := range []*nestedLoop{&pair.outer, &pair.inner} {
			if !loop.entered {
				return nil, fmt.Errorf("%s: unreachable loop phase", l.f)
			}
			env := maps.Clone(args)
			env[pair.outer.phis[0]] = firstCursor
			switch {
			case loop == &pair.inner:
				env[loop.phis[0]] = secondCursor
			case pair == &p.initial:
				if l.value(env, p.initialLimit) == nil {
					env[p.initialLimit] = secondCursor
				}
			default:
				env[loop.phis[1]] = secondCursor
			}
			tree, err := l.walk(nil, loop.header, env, nil)
			if err != nil {
				return nil, err
			}
			trees = append(trees, tree)
		}
	}
	return &Node{
		Kind: "branch",
		Cond: &Expr{Op: "slot", Type: "bool", ID: 0},
		Yes:  &Node{Kind: "branch", Cond: &Expr{Op: "slot", Type: "bool", ID: 1}, Yes: trees[1], No: trees[3]},
		No:   &Node{Kind: "branch", Cond: &Expr{Op: "slot", Type: "bool", ID: 1}, Yes: trees[0], No: trees[2]},
	}, nil
}

func (l *lowering) phasedNext(from *ssa.BasicBlock, loop *nestedLoop, env bindings, checks []*Expr) (*Node, error) {
	p := l.phased
	initial := loop == &p.initial.outer || loop == &p.initial.inner
	inner := loop == &p.initial.inner || loop == &p.repeated.inner
	pred := slices.Index(loop.header.Preds, from)
	if pred < 0 {
		return nil, l.fail(loop.phis[0], "missing predecessor")
	}
	if !loop.header.Dominates(from) {
		loop.entered = true
	}
	first := l.value(env, loop.phis[0].Edges[pred])
	var second *Expr
	switch loop {
	case &p.initial.outer:
		second = l.value(env, p.initialLimit)
	case &p.repeated.outer:
		second = l.value(env, loop.phis[1].Edges[pred])
	case &p.initial.inner:
		first, second = l.value(env, p.initial.outer.phis[0]), first
	case &p.repeated.inner:
		first, second = l.value(env, p.repeated.outer.phis[0]), first
	}
	if first == nil || second == nil {
		return nil, l.fail(loop.phis[0], "unresolved incoming cursor")
	}
	n := &Node{Kind: "next", Checks: checks, Values: []*Expr{
		{Op: "const", Type: "bool", Value: strconv.FormatBool(inner)},
		{Op: "const", Type: "bool", Value: strconv.FormatBool(initial)},
		first, second, env[nil],
	}}
	l.p.locations.exits[n] = l.site(loop.phis[0])
	return n, nil
}
