package core

import (
	"cmp"
	"fmt"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A proof can assume that the clock is never turned back, so it has to know which
// call of time.Now comes first. The key of a call doesn't say that. This file
// finds the order in the SSA form of each function, which Go runs as it stands: of
// two calls that one run reaches, the first is in an earlier block, or earlier in
// the same block. That holds for every block that no loop contains. Calls in loops
// are left out, and so are calls in code that the lowering took from another
// function. A call that is left out only makes the assumption weaker.

// clockCall is a call in the order in which a run reaches it: one of time.Now, or
// one of a function that can lead to one.
type clockCall struct {
	place  int
	number int // in the key, see threadWorld
	callee *Program
}

// stamp records where c is, for an expression that threadWorld gives a key.
func (l *lowering) stamp(e *Expr, c *ssa.Call) {
	if !l.whole || c.Parent() != l.f {
		return
	}
	if l.places == nil {
		l.places = callPlaces(l.f)
	}
	if place, ok := l.places[c]; ok {
		if l.p.places == nil {
			l.p.places = map[*Expr]int{}
		}
		l.p.places[e] = place
	}
}

// callPlaces numbers the calls of f outside of loops. If a run reaches two of them,
// it reaches the one with the smaller number first.
func callPlaces(f *ssa.Function) map[*ssa.Call]int {
	var order []*ssa.BasicBlock // in post-order
	seen := map[*ssa.BasicBlock]bool{}
	var visit func(*ssa.BasicBlock)
	visit = func(b *ssa.BasicBlock) {
		seen[b] = true
		for _, next := range b.Succs {
			if !seen[next] {
				visit(next)
			}
		}
		order = append(order, b)
	}
	visit(f.Blocks[0])
	slices.Reverse(order)
	places := map[*ssa.Call]int{}
	for _, b := range order {
		if onCycle(b) {
			continue
		}
		for _, inst := range b.Instrs {
			if c, ok := inst.(*ssa.Call); ok {
				places[c] = len(places) + 1
			}
		}
	}
	return places
}

// onCycle reports whether a run can reach b again after it left b.
func onCycle(b *ssa.BasicBlock) bool {
	seen := map[*ssa.BasicBlock]bool{}
	todo := slices.Clone(b.Succs)
	for len(todo) != 0 {
		next := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if next == b {
			return true
		}
		if !seen[next] {
			seen[next] = true
			todo = append(todo, next.Succs...)
		}
	}
	return false
}

// keyed notes the number of a call outside of the passes of a loop.
func (w *worldThread) keyed(e, base *Expr, number int) {
	place, ok := w.p.places[e]
	if !ok || base.Op == "slot" {
		return
	}
	c := clockCall{place: place, number: number}
	if e.Op == "call" {
		if c.callee = w.p.callee(e.ID); len(c.callee.clock) == 0 {
			return
		}
	}
	w.p.clock = append(w.p.clock, c)
}

// sortClock puts the calls in order. Calls with the same place are on different
// paths.
func (p *Program) sortClock() {
	slices.SortFunc(p.clock, func(a, b clockCall) int {
		return cmp.Or(cmp.Compare(a.place, b.place), cmp.Compare(a.number, b.number))
	})
	p.places = nil
}

// ClockKeys returns the keys of calls of time.Now as Lean terms, at most limit of
// them. Every run reaches those that it reaches in this order.
func (p *Program) ClockKeys(limit int) []string {
	if p.holed || p.joined || p.World != worldStart || !p.timeAnswers {
		return nil
	}
	var keys []string
	var visit func(*Program, string)
	visit = func(p *Program, base string) {
		for _, c := range p.clock {
			if len(keys) == limit {
				return
			}
			key := worldTerm(c.number, base)
			if c.callee != nil {
				visit(c.callee, key)
			} else {
				keys = append(keys, key)
			}
		}
	}
	visit(p, "([] : List (BitVec 8))")
	return keys
}

// worldTerm renders the key of call number id, after the key that led to it.
func worldTerm(id int, base string) string {
	var b strings.Builder
	for _, x := range worldPrefix(id) {
		fmt.Fprintf(&b, "%d#8 :: ", x)
	}
	return par(b.String() + base)
}
