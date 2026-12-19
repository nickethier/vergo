package core

import (
	"go/token"
	"go/types"
	"maps"

	"golang.org/x/tools/go/ssa"
)

// Each projection carries a code pointer and a slot keyed by the factory
// call. Returning the same function twice still shares one cell, while
// identical calls at separate sites have independent cells.
func (l *lowering) factoryInstruction(env bindings, inst ssa.Instruction) (bool, error) {
	switch v := inst.(type) {
	case *ssa.Extract:
		return l.factoryCode[v] != nil, nil
	case *ssa.Call:
		f := v.Call.StaticCallee()
		if f == nil || f.Signature.Results().Len() != 2 {
			return false, nil
		}
		if _, ok := f.Signature.Results().At(0).Type().Underlying().(*types.Signature); !ok {
			return false, nil
		}
		if !l.bindFactory(env, v, f) {
			return true, l.fail(v, "unsupported closure factory or escape")
		}
		return true, nil
	}
	return false, nil
}

func (l *lowering) bindFactory(env bindings, c *ssa.Call, f *ssa.Function) bool {
	if len(l.f.Blocks) != 1 || l.p.capabilities() != valueIR || f.Pkg == nil || f.Pkg != l.f.Pkg || f.Parent() != nil ||
		f.Synthetic != "" || f.Origin() != nil || f.Signature.Recv() != nil || len(f.Blocks) != 1 || len(f.Params) != 1 ||
		len(c.Call.Args) != 1 || !types.Identical(f.Params[0].Type(), types.Typ[types.Uint64]) {
		return false
	}
	seed := l.value(env, c.Call.Args[0])
	if seed == nil || seed.Type != "uint64" {
		return false
	}
	var addr *ssa.Alloc
	var initialized bool
	var pair [2]*ssa.Function
	for _, inst := range f.Blocks[0].Instrs {
		switch v := inst.(type) {
		case *ssa.Alloc:
			if addr != nil {
				return false
			}
			addr = v
		case *ssa.Store:
			if addr == nil || v.Addr != addr || v.Val != f.Params[0] || initialized {
				return false
			}
			initialized = true
		case *ssa.MakeClosure:
			if !initialized || len(v.Bindings) != 1 || v.Bindings[0] != addr {
				return false
			}
		case *ssa.Return:
			for i, result := range v.Results {
				literal, ok := result.(*ssa.MakeClosure)
				if !ok {
					return false
				}
				fn, ok := literal.Fn.(*ssa.Function)
				if !ok || fn.Parent() != f || len(fn.FreeVars) != 1 || len(fn.Blocks) == 0 ||
					!scalarFunction(fn) || fn.Signature.Results().Len() != 1 || !types.Identical(fn.Signature.Results().At(0).Type(), types.Typ[types.Uint64]) {
					return false
				}
				pair[i] = fn
			}
		default:
			return false
		}
	}
	if pair[0] == nil || pair[1] == nil {
		return false
	}
	env[c] = seed
	if l.factoryCode == nil {
		l.factoryCode = make(map[*ssa.Extract]*callable)
	}
	for _, ref := range *c.Referrers() {
		x, ok := ref.(*ssa.Extract)
		if !ok {
			return false
		}
		for _, use := range *x.Referrers() {
			call, ok := use.(*ssa.Call)
			if !ok || call.Call.Value != x {
				return false
			}
		}
		bound := l.target(pair[x.Index])
		bound.captures = []frameSlot{liveCell(c, "uint64")}
		l.factoryCode[x] = &bound
	}
	return true
}

// Use the same path walker as ordinary calls. Restrict the inlined body
// to total operations: dropping a check for a discarded call would mask a
// panic. The walker rejects cycles and accounts for branch expansion.
func (l *lowering) applyFactoryClosure(env bindings, c *ssa.Call, bound *callable, checks []*Expr, stores []ReceiverStore, index int) (*Node, error) {
	fn := bound.fn
	addr := fn.FreeVars[0]
	cell := bound.captures[0]
	local := bindings{addr: cell.load(env)}
	if local[addr] == nil {
		return nil, l.fail(c, "unbound factory cell")
	}
	for i, p := range fn.Params {
		x := l.value(env, c.Call.Args[i])
		if x == nil || x.Type != "uint64" {
			return nil, l.fail(c, "unsupported mutable closure argument")
		}
		local[p] = x
	}
	for _, b := range fn.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.UnOp:
				if v.Op == token.MUL && v.X == addr {
					continue
				}
			case *ssa.Store:
				if v.Addr == addr {
					continue
				}
			case *ssa.BinOp:
				switch v.Op {
				case token.ADD, token.SUB, token.EQL, token.NEQ, token.GTR, token.GEQ, token.LSS, token.LEQ:
					continue
				}
			case *ssa.Phi, *ssa.If, *ssa.Jump, *ssa.Return:
				continue
			}
			return nil, l.fail(inst, "unsupported mutable closure body")
		}
	}
	child := lowering{
		graph: l.graph, f: fn, p: l.p,
		locals: map[ssa.Value]string{addr: cell.valueType()},
		active: map[*ssa.BasicBlock]bool{}, seen: map[*ssa.BasicBlock]bool{},
	}
	return l.enterFrame(&child, c, index, local, checks, func(after bindings, result frameResult, _ int) (*Node, error) {
		caller := maps.Clone(env)
		if !cell.write(caller, after[addr]) {
			return nil, l.fail(c, "invalid factory cell result")
		}
		caller[c] = result.value
		return l.walkTail(c.Block(), index+1, caller, result.checks, stores)
	})
}
