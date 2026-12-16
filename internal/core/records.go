package core

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

func packageType(t *types.Named) bool {
	obj := t.Obj()
	return t.TypeParams().Len() == 0 && obj.Pkg() != nil && obj.Parent() == obj.Pkg().Scope()
}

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
		if !packageType(named) {
			return ""
		}
		r.Name = named.Obj().Name()
	}
	for i := range r.Fields {
		f := st.Field(i)
		typ := l.typ(f.Type())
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
	if _, ok := l.p.Records[t]; !ok && !isArray(t) {
		return nil
	}
	return l.zeroField(t, make(map[string]*Expr))
}

func (l *lowering) zeroField(t string, zeroes map[string]*Expr) *Expr {
	if e := zeroes[t]; e != nil {
		return e
	}
	if r, ok := l.p.Records[t]; ok {
		e := &Expr{Op: "struct", Type: t}
		for _, f := range r.Fields {
			e.Args = append(e.Args, l.zeroField(f.Type, zeroes))
		}
		zeroes[t] = e
		return e
	}
	if isArray(t) {
		return &Expr{Op: "zero-array", Type: t}
	}
	z := "0"
	switch {
	case t == "bool":
		z = "false"
	case isSlice(t):
		z = "[]"
	}
	return &Expr{Op: "const", Type: t, Value: z}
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
			if v.Op != token.MUL || v.X != addr {
				return false
			}
		case *ssa.Call:
			if allowCall == nil || !allowCall(v) {
				return false
			}
		case *ssa.IndexAddr:
			if !allowFields || v.X != addr || !localAccesses(v, false) {
				return false
			}
		case *ssa.FieldAddr:
			if !allowFields || v.X != addr || !localAccesses(v, true) {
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

// An address describes a path into the current root value. Loads snapshot the
// value at that path when the load executes, even when a store later changes it.
func (l *lowering) localLoad(env bindings, addr ssa.Value) *Expr {
	if l.triple != nil {
		if ref := l.triple.reference(env, addr); ref != nil && ref.ID != absent {
			return env[l.triple.roots[ref.ID]]
		}
	}
	switch a := addr.(type) {
	case *ssa.Parameter:
		if l.p.HasMemoryPair() {
			if i, ok := l.object(a); ok && i != absent {
				return env[l.f.Params[i]]
			}
		}
		if a == l.readOnly || l.p.WritableReceiver && a == l.f.Params[0] {
			return env[a]
		}
	case *ssa.Alloc:
		return env[a]
	case *ssa.FieldAddr:
		if p := l.localLoad(env, a.X); p != nil {
			return l.field(p, a.Field)
		}
	}
	return nil
}

func (l *lowering) localStore(env bindings, addr ssa.Value, val *Expr) bool {
	if l.triple != nil {
		if ref := l.triple.reference(env, addr); ref != nil && ref.ID != absent && val.Type == l.p.Inputs[3] {
			env[l.triple.roots[ref.ID]] = val
			return true
		}
	}
	switch a := addr.(type) {
	case *ssa.Parameter:
		if l.p.HasMemoryPair() {
			i, ok := l.object(a)
			if !ok || i == absent || val.Type != l.p.Inputs[2] {
				return false
			}
			env[l.f.Params[i]] = val
			return true
		}
		if !l.p.WritableReceiver || a != l.f.Params[0] || val.Type != l.p.Inputs[0] {
			return false
		}
		env[a] = val
		return true
	case *ssa.Alloc:
		if env[a] == nil || env[a].Type != val.Type {
			return false
		}
		env[a] = val
		return true
	case *ssa.FieldAddr:
		p := l.localLoad(env, a.X)
		if p == nil {
			return false
		}
		fields := l.p.Records[p.Type].Fields
		if fields[a.Field].Type != val.Type {
			return false
		}
		if fields[a.Field].Name == "_" {
			return true
		}
		args := make([]*Expr, len(fields))
		for i := range args {
			args[i] = l.field(p, i)
		}
		args[a.Field] = val
		return l.localStore(env, a.X, &Expr{Op: "struct", Type: p.Type, Args: args})
	default:
		return false
	}
}

// Capture a store to any receiver field, but never a store to a local copy.
func (l *lowering) recordStore(env bindings, v *ssa.Store, stores *[]ReceiverStore) error {
	var path []int
	if l.p.WritableReceiver {
		path = receiverPath(v.Addr, l.f.Params[0])
		t := l.p.Inputs[0]
		for _, i := range path {
			fields := l.p.Records[t].Fields
			if !l.work.charge(len(fields), maxIRSize) {
				return l.fail(v, "excessive receiver snapshot expansion")
			}
			t = fields[i].Type
		}
	}
	val := l.value(env, v.Val)
	if val == nil || !l.localStore(env, v.Addr, val) {
		return l.fail(v, "unsupported local storage or address use")
	}
	if len(path) > 0 {
		store := ReceiverStore{Field: path[0], Value: val}
		if len(path) > 1 {
			store.Path = path[1:]
		}
		*stores = append(*stores, store)
	}
	return nil
}

// Use immutable expressions for every snapshot. In particular, a store
// on one path must never mutate the environment retained on another.
func (l *lowering) localRecord(env bindings, inst ssa.Instruction) bool {
	switch v := inst.(type) {
	case *ssa.Alloc:
		if l.header != nil || (v.Heap || !localAccesses(v, true)) && !boxedLocal(v) {
			return false
		}
		env[v] = l.zeroRecord(l.typ(v.Type().(*types.Pointer).Elem()))
		return env[v] != nil
	case *ssa.FieldAddr:
		return l.localLoad(env, v.X) != nil
	case *ssa.UnOp:
		env[v] = l.localLoad(env, v.X)
		return env[v] != nil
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
