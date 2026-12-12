package core

import (
	"fmt"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

type nestedLoop struct {
	header  *ssa.BasicBlock
	phis    []*ssa.Phi
	entered bool
}

type nestedLoops struct {
	outer, inner nestedLoop
}

func (l *lowering) naturalLoop(h *ssa.BasicBlock, maxPhis int) (nestedLoop, map[*ssa.BasicBlock]bool, error) {
	loop := nestedLoop{header: h}
	var pending []*ssa.BasicBlock
	hasPreheader := false
	for _, b := range h.Preds {
		if h.Dominates(b) {
			pending = append(pending, b)
		} else {
			hasPreheader = true
		}
	}
	if !hasPreheader {
		return loop, nil, l.fail(h.Instrs[0], "missing preheader")
	}
	blocks := map[*ssa.BasicBlock]bool{h: true}
	for len(pending) > 0 {
		last := len(pending) - 1
		b := pending[last]
		pending = pending[:last]
		if blocks[b] {
			continue
		}
		if !h.Dominates(b) {
			return loop, nil, l.fail(b.Instrs[0], "loop has an alternate entry")
		}
		blocks[b] = true
		pending = append(pending, b.Preds...)
	}
	for _, inst := range h.Instrs {
		phi, ok := inst.(*ssa.Phi)
		if !ok {
			break
		}
		if len(loop.phis) == maxPhis || l.typ(phi.Type()) != "int" {
			return loop, nil, l.fail(phi, "unsupported nested loop phi")
		}
		loop.phis = append(loop.phis, phi)
	}
	if len(loop.phis) == 0 {
		return loop, nil, l.fail(h.Instrs[0], "missing nested loop phi")
	}
	return loop, blocks, nil
}

func (l *lowering) findNestedLoops(outer, inner *ssa.BasicBlock) error {
	if inner.Dominates(outer) {
		outer, inner = inner, outer
	}
	loops, err := l.nestedPair(outer, inner)
	if err != nil {
		return err
	}
	l.header = outer
	l.nested = &loops
	l.p.Slots = []string{"bool", "int", "int", "[]uint64"}
	return nil
}

func (l *lowering) nestedPair(outer, inner *ssa.BasicBlock) (nestedLoops, error) {
	var loops nestedLoops
	if !outer.Dominates(inner) {
		return loops, l.fail(inner.Instrs[0], "writable loops must be nested")
	}
	outerLoop, outerBlocks, err := l.naturalLoop(outer, 2)
	if err != nil {
		return loops, err
	}
	innerLoop, innerBlocks, err := l.naturalLoop(inner, 1)
	if err != nil {
		return loops, err
	}
	for b := range innerBlocks {
		if b == outer || !outerBlocks[b] {
			return loops, l.fail(inner.Instrs[0], "writable loops must be nested")
		}
	}
	for _, pred := range inner.Preds {
		if !outerBlocks[pred] {
			return loops, l.fail(inner.Instrs[0], "inner predecessor must be inside outer loop")
		}
	}
	if len(outerLoop.phis) == 2 {
		if err := l.orderOuterCursors(outerLoop, inner); err != nil {
			return loops, err
		}
	}
	return nestedLoops{outer: outerLoop, inner: innerLoop}, nil
}

func (l *lowering) orderOuterCursors(outer nestedLoop, inner *ssa.BasicBlock) error {
	// Collect the inner phase through its exits, stopping at either header.
	phase := make(map[*ssa.BasicBlock]bool)
	pending := []*ssa.BasicBlock{inner}
	for len(pending) > 0 {
		last := len(pending) - 1
		b := pending[last]
		pending = pending[:last]
		if b == outer.header || phase[b] {
			continue
		}
		phase[b] = true
		pending = append(pending, b.Succs...)
	}

	first, second := outer.phis[0], outer.phis[1]
	if usedInPhase(second, phase) {
		if usedInPhase(first, phase) {
			return l.fail(second, "both outer cursors are live in the inner phase")
		}
		outer.phis[0], outer.phis[1] = second, first
	}
	return nil
}

func usedInPhase(value *ssa.Phi, phase map[*ssa.BasicBlock]bool) bool {
	for _, ref := range *value.Referrers() {
		if phi, ok := ref.(*ssa.Phi); ok {
			// Phi operands are used on their incoming edges. A use on
			// an outer-to-inner edge belongs to the outer phase.
			for i, edge := range phi.Edges {
				if edge == value && phase[phi.Block().Preds[i]] {
					return true
				}
			}
		} else if phase[ref.Block()] {
			return true
		}
	}
	return false
}

func (l *lowering) nestedStep(args bindings) (*Node, error) {
	loops := l.nested
	if !loops.outer.entered {
		return nil, fmt.Errorf("%s: unreachable outer loop", l.f)
	}
	// The first cursor survives both phases. The second slot holds the
	// second outer phi or the inner phi, depending on the phase.
	for i, phi := range loops.outer.phis {
		args[phi] = &Expr{Op: "slot", Type: "int", ID: i + 1}
	}
	args[nil] = &Expr{Op: "slot", Type: "[]uint64", ID: 3}
	outer, err := l.walk(nil, loops.outer.header, maps.Clone(args), nil)
	if err != nil {
		return nil, err
	}
	if !loops.inner.entered {
		return nil, fmt.Errorf("%s: unreachable inner loop", l.f)
	}
	if len(loops.outer.phis) == 2 {
		delete(args, loops.outer.phis[1])
	}
	args[loops.inner.phis[0]] = &Expr{Op: "slot", Type: "int", ID: 2}
	inner, err := l.walk(nil, loops.inner.header, args, nil)
	if err != nil {
		return nil, err
	}
	return &Node{
		Kind: "branch",
		Cond: &Expr{Op: "slot", Type: "bool", ID: 0},
		Yes:  inner,
		No:   outer,
	}, nil
}

func (l *lowering) nestedNext(from, to *ssa.BasicBlock, env bindings, checks []*Expr) (*Node, error) {
	loops := l.nested
	loop := &loops.outer
	if to == loops.inner.header {
		loop = &loops.inner
	}
	pred := slices.Index(to.Preds, from)
	if pred < 0 {
		return nil, l.fail(loop.phis[0], "missing predecessor")
	}
	if !to.Dominates(from) {
		loop.entered = true
	}
	indices := make([]*Expr, 0, 2)
	for _, phi := range loop.phis {
		incoming := l.value(env, phi.Edges[pred])
		if incoming == nil {
			return nil, l.fail(phi, "unresolved incoming value")
		}
		indices = append(indices, incoming)
	}
	phase := "false"
	outerIndex, innerIndex := indices[0], &Expr{Op: "const", Type: "int", Value: "0"}
	if loop == &loops.inner {
		phase = "true"
		outerIndex, innerIndex = l.value(env, loops.outer.phis[0]), indices[0]
		if outerIndex == nil {
			return nil, l.fail(loop.phis[0], "missing outer index at inner loop edge")
		}
	} else if len(indices) == 2 {
		innerIndex = indices[1]
	}
	n := &Node{Kind: "next", Checks: checks, Values: []*Expr{{Op: "const", Type: "bool", Value: phase}, outerIndex, innerIndex, env[nil]}}
	l.p.locations.exits[n] = l.site(loop.phis[0])
	return n, nil
}
