package core

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A borrowed cell has no aliases: only direct loads, stores, and (for a
// local, not a receiver) direct calls using it as their sole pointer operand.
func localUses(cell ssa.Value, methods bool) bool {
	refs := cell.Referrers()
	if refs == nil {
		return false
	}
	for _, use := range *refs {
		switch v := use.(type) {
		case *ssa.UnOp:
			if v.Op == token.MUL && v.X == cell {
				continue
			}
		case *ssa.Store:
			if v.Addr == cell && v.Val != cell {
				continue
			}
		case *ssa.Call:
			f := v.Call.StaticCallee()
			if methods && f != nil && f.Signature.Recv() != nil && len(v.Call.Args) == 1 && v.Call.Args[0] == cell {
				continue
			}
		}
		return false
	}
	return true
}

func (l *lowering) findScalarLocals() error {
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			a, ok := inst.(*ssa.Alloc)
			if !ok {
				continue
			}
			ptr := a.Type().(*types.Pointer)
			// SSA conservatively marks cells passed into calls as heap cells;
			// localUses and the callee receiver check establish non-escape here.
			if l.loops != nil || l.header == nil || b == l.header || !b.Dominates(l.header) || l.typ(ptr.Elem()) != "uint64" || !localUses(a, true) {
				return l.fail(a, "unsupported scalar local (escapes, aliases, or is allocated inside the loop)")
			}
			l.locals = append(l.locals, a)
			l.p.Slots = append(l.p.Slots, "uint64")
		}
	}
	if len(l.locals) == 0 {
		return nil
	}
	for _, a := range l.locals {
		l.carried = append(l.carried, a)
	}
	// Preserve checked preheader values as immutable live-ins, so neither
	// renderer re-executes their computations outside the entry's guards.
	live := liveAfterPhis(l.f.Blocks)[l.header]
	for _, b := range l.f.Blocks {
		if b == l.header || !b.Dominates(l.header) {
			continue
		}
		for _, inst := range b.Instrs {
			v, ok := inst.(ssa.Value)
			if !ok || !live[v] || l.isScalarLocal(v) {
				continue
			}
			t := l.typ(v.Type())
			if !number(t) {
				return l.fail(inst, "unsupported scalar live-in")
			}
			l.carried = append(l.carried, v)
			l.p.Slots = append(l.p.Slots, t)
		}
	}
	return nil
}

func (l *lowering) isScalarLocal(v ssa.Value) bool {
	a, ok := v.(*ssa.Alloc)
	return ok && slices.Contains(l.locals, a)
}

func (l *lowering) scalarStorage(env bindings, inst ssa.Instruction) bool {
	cell := func(v ssa.Value) bool { return v == l.receiver || l.isScalarLocal(v) }
	switch v := inst.(type) {
	case *ssa.Alloc:
		if l.isScalarLocal(v) {
			env[v] = &Expr{Op: "const", Type: "uint64", Value: "0"}
			return true
		}
	case *ssa.Store:
		if x := l.value(env, v.Val); cell(v.Addr) && env[v.Addr] != nil && x != nil && x.Type == "uint64" {
			env[v.Addr] = x
			return true
		}
	case *ssa.UnOp:
		if v.Op == token.MUL && cell(v.X) && env[v.X] != nil {
			env[v] = env[v.X]
			return true
		}
	}
	return false
}
