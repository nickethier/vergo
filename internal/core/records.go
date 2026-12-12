package core

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// Keep type identities separate across packages, even for equal layouts.
// The compiler has already checked assignments and resolved aliases.
func (l *lowering) record(t types.Type) string {
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		return ""
	}
	key := "record:" + types.TypeString(t, func(p *types.Package) string { return p.Path() })
	if _, ok := l.p.Records[key]; ok {
		return key
	}
	r := Record{Fields: make([]Field, st.NumFields())}
	if named, ok := t.(*types.Named); ok {
		if named.TypeParams().Len() != 0 || named.Obj().Parent() != named.Obj().Pkg().Scope() {
			return ""
		}
		r.Name = named.Obj().Name()
	}
	for i := range r.Fields {
		f := st.Field(i)
		typ := primitive(l.resolve(f.Type()))
		if typ == "" {
			return ""
		}
		r.Fields[i] = Field{f.Name(), typ}
	}
	if l.p.Records == nil {
		l.p.Records = make(map[string]Record)
	}
	l.p.Records[key] = r
	return key
}

func (l *lowering) zeroRecord(t string) *Expr {
	r, ok := l.p.Records[t]
	if !ok {
		return nil
	}
	e := &Expr{Op: "struct", Type: t}
	for _, f := range r.Fields {
		z := "0"
		switch f.Type {
		case "bool":
			z = "false"
		case "[]uint64":
			z = "[]"
		}
		e.Args = append(e.Args, &Expr{Op: "const", Type: f.Type, Value: z})
	}
	return e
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

func (l *lowering) field(p *Expr, i int) *Expr {
	if p.Op == "struct" {
		return p.Args[i]
	}
	return &Expr{Op: "field", Type: l.p.Records[p.Type].Fields[i].Type, ID: i, Args: []*Expr{p}}
}

// Use immutable expressions for every snapshot. In particular, a store
// on one path must never mutate the environment retained on another.
func (l *lowering) localRecord(env bindings, inst ssa.Instruction) bool {
	switch v := inst.(type) {
	case *ssa.Alloc:
		if v.Heap || l.header != nil || !localAccesses(v, true) {
			return false
		}
		env[v] = l.zeroRecord(l.typ(v.Type().(*types.Pointer).Elem()))
		return env[v] != nil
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
			if env[addr] == nil || val.Type != env[addr].Type {
				return false
			}
			env[addr] = val
		case *ssa.FieldAddr:
			p := env[addr.X]
			if p == nil || val.Type != l.p.Records[p.Type].Fields[addr.Field].Type {
				return false
			}
			args := make([]*Expr, len(l.p.Records[p.Type].Fields))
			for i := range args {
				args[i] = l.field(p, i)
			}
			if l.p.Records[p.Type].Fields[addr.Field].Name != "_" {
				args[addr.Field] = val
			}
			env[addr.X] = &Expr{Op: "struct", Type: p.Type, Args: args}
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
			env[v] = l.field(env[addr.X], addr.Field)
		default:
			return false
		}
	case *ssa.Field:
		p := l.value(env, v.X)
		if p == nil || v.Field >= len(l.p.Records[p.Type].Fields) {
			return false
		}
		env[v] = l.field(p, v.Field)
	default:
		return false
	}
	return true
}
