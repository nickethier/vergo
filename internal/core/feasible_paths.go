package core

import (
	"cmp"
	"fmt"
	"go/token"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Code that goes where a call was often ends with a value that the next branch
// tests, as in
//
//	if err := flush(); err != nil { return err }
//
// The path on which flush fails and the function goes on is in the graph of the
// function, but Go never takes it. pathLeads leaves such paths out: it remembers
// which values are nil and which conditions hold.

// maxPathStates limits the work for one question. Beyond it, any path counts.
const maxPathStates = 2000

// pathFacts says of a condition whether it holds, and of any other value whether
// it is not nil.
type pathFacts map[ssa.Value]bool

func (f pathFacts) of(v ssa.Value) (yes, known bool) {
	switch x := v.(type) {
	case *ssa.Const:
		if x.Value == nil {
			return false, x.IsNil()
		}
		return x.Value.ExactString() == "true", isBoolean(x.Type())
	case *ssa.MakeInterface, *ssa.Alloc, *ssa.MakeMap, *ssa.MakeSlice, *ssa.MakeClosure:
		return true, true
	case *ssa.Call:
		if c := x.Call.StaticCallee(); c != nil && (c.String() == "fmt.Errorf" || c.String() == "errors.New") {
			return true, true
		}
	case *ssa.BinOp:
		if other, null := nilComparison(x); null {
			if yes, known = f.of(other); known {
				return yes == (x.Op == token.NEQ), true
			}
		}
	}
	yes, known = f[v]
	return yes, known
}

// learn adds that v is yes.
func (f pathFacts) learn(v ssa.Value, yes bool) {
	f[v] = yes
	if x, ok := v.(*ssa.BinOp); ok {
		if other, null := nilComparison(x); null {
			f[other] = yes == (x.Op == token.NEQ)
		}
	}
}

func (f pathFacts) key(b *ssa.BasicBlock) string {
	list := make([]string, 0, len(f))
	for v, yes := range f {
		list = append(list, fmt.Sprintf("%p=%t", v, yes))
	}
	slices.SortFunc(list, cmp.Compare[string])
	return fmt.Sprintf("%d:", b.Index) + strings.Join(list, ",")
}

// nilComparison returns what x compares with nil.
func nilComparison(x *ssa.BinOp) (ssa.Value, bool) {
	if x.Op != token.EQL && x.Op != token.NEQ {
		return nil, false
	}
	if c, ok := x.Y.(*ssa.Const); ok && c.IsNil() {
		return x.X, true
	}
	if c, ok := x.X.(*ssa.Const); ok && c.IsNil() {
		return x.Y, true
	}
	return nil, false
}

// factsAt returns what holds whenever b runs.
func factsAt(b *ssa.BasicBlock) pathFacts {
	facts := pathFacts{}
	for ; b.Idom() != nil; b = b.Idom() {
		d := b.Idom()
		if branch, ok := d.Instrs[len(d.Instrs)-1].(*ssa.If); ok && len(b.Preds) == 1 && d.Succs[0] != d.Succs[1] {
			facts.learn(branch.Cond, b == d.Succs[0])
		}
	}
	return facts
}

type pathStep struct {
	from, to *ssa.BasicBlock
	facts    pathFacts
}

// into returns a goal for pathLeads: the step that gets to use.
func into(use handedUse) func(pathStep) bool {
	return func(s pathStep) bool { return s.to == use.inst.Block() && (use.from == nil || s.from == use.from) }
}

// pathLeads reports whether code that takes one of the steps can take one that
// goal accepts, without a run of the block made before it.
func pathLeads(pending []pathStep, goal func(pathStep) bool, made *ssa.BasicBlock) bool {
	seen := map[string]bool{}
	for len(pending) != 0 {
		s := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if goal(s) {
			return true
		}
		if s.to == made {
			continue
		}
		facts := s.facts.enter(s.from, s.to)
		key := facts.key(s.to)
		if seen[key] {
			continue
		}
		seen[key] = true
		if len(seen) > maxPathStates {
			return true
		}
		pending = append(pending, facts.steps(s.to)...)
	}
	return false
}

// enter returns what is known at the start of b for code that comes from from.
func (f pathFacts) enter(from, b *ssa.BasicBlock) pathFacts {
	facts := pathFacts{}
	for v, yes := range f {
		if inst, ok := v.(ssa.Instruction); !ok || inst.Block() != b {
			facts[v] = yes
		}
	}
	edge := slices.Index(b.Preds, from)
	if edge < 0 || slices.Contains(b.Preds[edge+1:], from) {
		return facts
	}
	for _, inst := range b.Instrs {
		phi, ok := inst.(*ssa.Phi)
		if !ok {
			break
		}
		if yes, known := f.of(phi.Edges[edge]); known {
			facts[phi] = yes
		}
	}
	return facts
}

// steps lists the ways out of b.
func (f pathFacts) steps(b *ssa.BasicBlock) (out []pathStep) {
	branch, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If)
	if !ok || b.Succs[0] == b.Succs[1] {
		for _, next := range b.Succs {
			out = append(out, pathStep{b, next, f})
		}
		return out
	}
	yes, known := f.of(branch.Cond)
	for i, next := range b.Succs {
		if known && yes != (i == 0) {
			continue
		}
		facts := pathFacts{branch.Cond: i == 0}
		for v, yes := range f {
			facts[v] = yes
		}
		facts.learn(branch.Cond, i == 0)
		out = append(out, pathStep{b, next, facts})
	}
	return out
}

// feasiblyFollows is follows, without the paths that Go never takes.
func feasiblyFollows(use handedUse, at ssa.Instruction, made *ssa.BasicBlock) bool {
	b := at.Block()
	if use.from == b {
		return true
	}
	if use.from == nil {
		if !follows(use.inst, at, made) {
			return false
		}
		if use.inst.Block() == b && slices.Index(b.Instrs, use.inst) > slices.Index(b.Instrs, at) {
			return true
		}
	}
	return pathLeads(factsAt(b).steps(b), into(use), made)
}

// comesThrough reports whether use can see the value that phi gets from its edge i.
func comesThrough(phi *ssa.Phi, i int, use handedUse) bool {
	b := phi.Block()
	if use.from == nil && use.inst.Block() == b {
		return true
	}
	// The first step enters the block of phi, and no later one may.
	facts := factsAt(b.Preds[i]).enter(b.Preds[i], b)
	return pathLeads(facts.steps(b), into(use), b)
}
