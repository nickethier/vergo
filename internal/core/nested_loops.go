package core

import (
	"fmt"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

type nestedLoop struct {
	header    *ssa.BasicBlock
	preheader *ssa.BasicBlock
	phi       *ssa.Phi
	entered   bool
}

type nestedLoops struct {
	outer, inner nestedLoop
}

func (l *lowering) naturalLoop(h *ssa.BasicBlock) (nestedLoop, map[*ssa.BasicBlock]bool, error) {
	loop := nestedLoop{header: h}
	var pending []*ssa.BasicBlock
	for _, b := range h.Preds {
		if h.Dominates(b) {
			pending = append(pending, b)
		} else {
			if loop.preheader != nil {
				return loop, nil, l.fail(h.Instrs[0], "multiple preheaders")
			}
			loop.preheader = b
		}
	}
	if loop.preheader == nil {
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
	phi, ok := h.Instrs[0].(*ssa.Phi)
	if !ok || l.typ(phi.Type()) != "int" {
		return loop, nil, l.fail(h.Instrs[0], "nested loop requires one int phi per header")
	}
	if _, ok := h.Instrs[1].(*ssa.Phi); ok {
		return loop, nil, l.fail(h.Instrs[1], "nested loop requires one int phi per header")
	}
	loop.phi = phi
	return loop, blocks, nil
}

func (l *lowering) findNestedLoops(outer, inner *ssa.BasicBlock) error {
	if inner.Dominates(outer) {
		outer, inner = inner, outer
	}
	if !outer.Dominates(inner) {
		return l.fail(inner.Instrs[0], "writable loops must be nested")
	}
	outerLoop, outerBlocks, err := l.naturalLoop(outer)
	if err != nil {
		return err
	}
	innerLoop, innerBlocks, err := l.naturalLoop(inner)
	if err != nil {
		return err
	}
	for b := range innerBlocks {
		if b == outer || !outerBlocks[b] {
			return l.fail(inner.Instrs[0], "writable loops must be nested")
		}
	}
	if !outerBlocks[innerLoop.preheader] {
		return l.fail(inner.Instrs[0], "inner preheader must be inside outer loop")
	}
	l.header = outer
	l.nested = &nestedLoops{outer: outerLoop, inner: innerLoop}
	l.p.Slots = []string{"bool", "int", "int", "[]uint64"}
	return nil
}

func (l *lowering) nestedStep(args bindings) (*Node, error) {
	loops := l.nested
	if !loops.outer.entered {
		return nil, fmt.Errorf("%s: unreachable outer loop", l.f)
	}
	// Only parameters, current phis and memory survive a transition.
	args[loops.outer.phi] = &Expr{Op: "slot", Type: "int", ID: 1}
	args[nil] = &Expr{Op: "slot", Type: "[]uint64", ID: 3}
	outer, err := l.walk(nil, loops.outer.header, maps.Clone(args), nil)
	if err != nil {
		return nil, err
	}
	if !loops.inner.entered {
		return nil, fmt.Errorf("%s: unreachable inner loop", l.f)
	}
	args[loops.inner.phi] = &Expr{Op: "slot", Type: "int", ID: 2}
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
		return nil, l.fail(loop.phi, "missing predecessor")
	}
	if from == loop.preheader {
		if loop.entered {
			return nil, l.fail(loop.phi, "multiple paths into loop")
		}
		loop.entered = true
	}
	incoming := l.value(env, loop.phi.Edges[pred])
	if incoming == nil {
		return nil, l.fail(loop.phi, "unresolved incoming value")
	}
	phase := &Expr{Op: "const", Type: "bool", Value: "false"}
	outerIndex, innerIndex := incoming, &Expr{Op: "const", Type: "int", Value: "0"}
	if loop == &loops.inner {
		phase.Value = "true"
		outerIndex, innerIndex = l.value(env, loops.outer.phi), incoming
		if outerIndex == nil {
			return nil, l.fail(loop.phi, "missing outer index at inner loop edge")
		}
	}
	n := &Node{Kind: "next", Checks: checks, Values: []*Expr{phase, outerIndex, innerIndex, env[nil]}}
	l.p.locations.exits[n] = l.site(loop.phi)
	return n, nil
}
