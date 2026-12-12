package core

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// PoolType describes the first supported record layout. Identity here is
// structural, but Go has already checked nominal assignments and calls.
const PoolType = "struct{A,B uint64}"

func isPool(t types.Type) bool {
	s, ok := t.Underlying().(*types.Struct)
	if !ok || s.NumFields() != 2 {
		return false
	}
	for i, name := range []string{"A", "B"} {
		f := s.Field(i)
		if f.Name() != name || f.Embedded() || !types.Identical(f.Type(), types.Typ[types.Uint64]) {
			return false
		}
	}
	return true
}

// An addressable local only models a value if all accesses are direct and
// nonescaping. Reject pointer comparisons, pointer phis, address passing,
// stores through aliases and every other observation of the address.
func localAccesses(addr ssa.Value, allowFields bool) bool {
	return directAccesses(addr, allowFields, nil)
}

func directAccesses(addr ssa.Value, allowFields bool, allowCall func(*ssa.Call) bool) bool {
	refs := addr.Referrers()
	if refs == nil {
		return false
	}
	for _, ref := range *refs {
		switch v := ref.(type) {
		case *ssa.Store:
			if v.Addr != addr {
				return false
			}
		case *ssa.UnOp:
			if v.Op != token.MUL {
				return false
			}
		case *ssa.Call:
			if allowCall == nil || !allowCall(v) {
				return false
			}
		case *ssa.FieldAddr:
			if !allowFields || !localAccesses(v, false) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

func field(p *Expr, i int) *Expr {
	if p.Op == "struct" {
		return p.Args[i]
	}
	return &Expr{Op: "field", Type: "uint64", ID: i, Args: []*Expr{p}}
}

// Use immutable expressions for every snapshot. In particular, a store
// on one path must never mutate the environment retained on another.
func (l *lowering) localRecord(env bindings, inst ssa.Instruction) bool {
	switch v := inst.(type) {
	case *ssa.Alloc:
		if v.Heap || l.header != nil || !isPool(v.Type().(*types.Pointer).Elem()) || !localAccesses(v, true) {
			return false
		}
		z := &Expr{Op: "const", Type: "uint64", Value: "0"}
		env[v] = &Expr{Op: "struct", Type: PoolType, Args: []*Expr{z, z}}
	case *ssa.FieldAddr:
		a, ok := v.X.(*ssa.Alloc)
		return ok && env[a] != nil
	case *ssa.Store:
		val := l.value(env, v.Val)
		if val == nil {
			return false
		}
		switch addr := v.Addr.(type) {
		case *ssa.Alloc:
			if env[addr] == nil || val.Type != PoolType {
				return false
			}
			env[addr] = val
		case *ssa.FieldAddr:
			p := env[addr.X]
			if p == nil || p.Type != PoolType || val.Type != "uint64" {
				return false
			}
			args := []*Expr{field(p, 0), field(p, 1)}
			args[addr.Field] = val
			env[addr.X] = &Expr{Op: "struct", Type: PoolType, Args: args}
		default:
			return false
		}
	case *ssa.UnOp:
		switch addr := v.X.(type) {
		case *ssa.Alloc:
			if env[addr] == nil {
				return false
			}
			env[v] = env[addr]
		case *ssa.FieldAddr:
			if env[addr.X] == nil {
				return false
			}
			env[v] = field(env[addr.X], addr.Field)
		default:
			return false
		}
	case *ssa.Field:
		p := env[v.X]
		if p == nil || p.Type != PoolType {
			return false
		}
		env[v] = field(p, v.Field)
	default:
		return false
	}
	return true
}
