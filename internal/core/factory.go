package core

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// Each projection has a static code pointer. Its tuple (the factory call)
// is the shared cell identity in the path-local environment. Updating that
// binding preserves old reads and isolates synthetic branches such as map
// lookups, even though the caller has only one SSA block.
func (l *lowering) factoryInstruction(env bindings, inst ssa.Instruction) (bool, error) {
	switch v := inst.(type) {
	case *ssa.Extract:
		return l.factoryCode[v] != nil, nil
	case *ssa.Call:
		if x, ok := v.Call.Value.(*ssa.Extract); ok {
			if closure := l.factoryCode[x]; closure != nil {
				if !l.applyFactoryClosure(env, v, closure, x.Tuple) {
					return true, l.fail(v, "unsupported mutable closure body")
				}
				return true, nil
			}
		}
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
				if !ok || fn.Parent() != f || len(fn.FreeVars) != 1 || len(fn.Blocks) != 1 ||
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
		l.factoryCode = make(map[*ssa.Extract]*ssa.Function)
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
		l.factoryCode[x] = pair[x.Index]
	}
	return true
}

// Inline only total instructions. Missing a panic check would otherwise
// change the caller even when the result of the closure call is discarded.
func (l *lowering) applyFactoryClosure(env bindings, c *ssa.Call, fn *ssa.Function, cell ssa.Value) bool {
	if env[cell] == nil || !l.work.charge(len(fn.Blocks[0].Instrs), maxIRSize) {
		return false
	}
	local := make(bindings)
	for i, p := range fn.Params {
		x := l.value(env, c.Call.Args[i])
		if x == nil || x.Type != "uint64" {
			return false
		}
		local[p] = x
	}
	addr := fn.FreeVars[0]
	for _, inst := range fn.Blocks[0].Instrs {
		switch v := inst.(type) {
		case *ssa.UnOp:
			if v.Op != token.MUL || v.X != addr {
				return false
			}
			local[v] = env[cell]
		case *ssa.BinOp:
			if v.Op != token.ADD && v.Op != token.SUB {
				return false
			}
			e := l.binary(v, l.operands(local))
			if e == nil || e.Type != "uint64" {
				return false
			}
			local[v] = e
		case *ssa.Store:
			x := l.value(local, v.Val)
			if v.Addr != addr || x == nil || x.Type != "uint64" {
				return false
			}
			env[cell] = x
		case *ssa.Return:
			env[c] = l.value(local, v.Results[0])
			return env[c] != nil
		default:
			return false
		}
	}
	return false
}
