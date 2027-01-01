package core

import (
	"errors"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// packageType reports whether a package declares t. An instance such as
// Set[string] counts if that is so for its type arguments too.
func packageType(t *types.Named) bool {
	obj := t.Obj()
	if t.TypeParams().Len() != t.TypeArgs().Len() || obj.Pkg() == nil || obj.Parent() != obj.Pkg().Scope() {
		return false
	}
	for arg := range t.TypeArgs().Types() {
		if !plainType(arg) {
			return false
		}
	}
	return true
}

// recordBase is a record key without type arguments.
func recordBase(key string) string {
	if !strings.HasSuffix(key, "]") {
		return key // The key of a memory record can start with map[.
	}
	base, _, _ := strings.Cut(key, "[")
	return base
}

// declaredType is true for a type without type parameters, also one that a function
// declares.
func declaredType(t *types.Named) bool { return packageType(t) || localType(t) }

// localType is true for a type that a function declares, unless the function has
// type parameters: such a type could mean something else in each instance.
func localType(t *types.Named) bool {
	obj := t.Obj()
	if t.TypeParams().Len() != 0 || obj.Pkg() == nil || obj.Parent() == nil || obj.Parent() == obj.Pkg().Scope() {
		return false
	}
	for s := obj.Parent(); s != nil; s = s.Parent() {
		for _, name := range s.Names() {
			if o, ok := s.Lookup(name).(*types.TypeName); ok {
				if _, param := o.Type().(*types.TypeParam); param {
					return false
				}
			}
		}
	}
	return true
}

// localKey tells the types in t that functions declare from others with the same
// name. It counts them in the order of the source.
func localKey(t types.Type) string {
	switch t := types.Unalias(t).(type) {
	case *types.Named:
		if localType(t) {
			return "#" + strconv.Itoa(localNumber(t.Obj()))
		}
	case *types.Struct:
		key := ""
		for f := range t.Fields() {
			key += localKey(f.Type())
		}
		return key
	case *types.Slice:
		return localKey(t.Elem())
	case *types.Array:
		return localKey(t.Elem())
	case *types.Pointer:
		return localKey(t.Elem())
	case *types.Map:
		return localKey(t.Key()) + localKey(t.Elem())
	}
	return ""
}

func localNumber(obj *types.TypeName) int {
	n := 0
	var visit func(*types.Scope) bool
	visit = func(s *types.Scope) bool {
		for child := range s.Children() {
			if o, ok := child.Lookup(obj.Name()).(*types.TypeName); ok && o.Parent() == child {
				if n++; o == obj {
					return true
				}
			}
			if visit(child) {
				return true
			}
		}
		return false
	}
	visit(obj.Pkg().Scope())
	return n
}

// Keep type identities separate across packages, even for equal layouts.
// The compiler has already checked assignments and resolved aliases.
func (l *lowering) record(t types.Type) string {
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		return ""
	}
	key := recordKey(t)
	if _, ok := l.p.Records[key]; ok {
		return key
	}
	if slices.Contains(l.outer, key) {
		return "" // A slice in t can hold t again.
	}
	l.outer = append(l.outer, key)
	defer func() { l.outer = l.outer[:len(l.outer)-1] }()
	var r Record
	var skips *skipSet
	if l.graph != nil && l.skips.covers(t) {
		skips = l.skips
	}
	if named, ok := t.(*types.Named); ok {
		if !declaredType(named) || l.graph != nil && len(l.types) != 0 && named.TypeArgs().Len() != 0 {
			return "" // A copy without type parameters has a model for it.
		}
		r.Name = named.Obj().Name()
	}
	r.Fields = make([]Field, 0, st.NumFields())
	for i := range st.NumFields() {
		f := st.Field(i)
		if skips != nil && !skips.models(t, f.Type()) {
			r.Skipped = append(r.Skipped, SkippedField{i, f.Name(), types.TypeString(f.Type(), (*types.Package).Path)})
			continue
		}
		held := false
		if _, ok := l.resolve(f.Type()).Underlying().(*types.Map); ok {
			if l.graph == nil || !l.mapField(t, f.Type()) && (!l.opaqueMaps || opaqueMap(f.Type()) == nil) && (skips == nil || !skips.parts || !skips.partialElement(f.Type())) {
				if l.graph != nil && opaqueMap(f.Type()) != nil {
					noteMet(l.meetsOpaque)
				}
				return ""
			}
			if l.missedMap = !l.fieldMaps; l.missedMap {
				return ""
			}
			held = l.heldMaps
		}
		typ := ""
		if held {
			typ = l.heldMapField(l.resolve(f.Type()))
		} else {
			typ = l.argument(f.Type())
			if l.graph != nil && l.nils.field(key, i) {
				typ = l.nilPair(typ)
			}
		}
		if typ == "" {
			return ""
		}
		r.Fields = append(r.Fields, Field{f.Name(), typ})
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
		if r.Linked {
			return nilNode(t)
		}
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
	return zeroLiteral(t)
}

func zeroLiteral(t string) *Expr {
	z := "0"
	switch {
	case t == "bool", t == dependencyFlag:
		z = "false"
	case t == "string":
		z = ""
	case isSequence(t) || isMap(t):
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
	if p.Op == "const" && i == pointerFlag && l.p.Records[p.Type].Linked {
		return boolLiteral(false)
	}
	return &Expr{Op: "field", Type: l.p.fields(p.Type)[i].Type, ID: i, Args: []*Expr{p}}
}

// goField selects a field by its index in the Go struct. It returns nil for a
// field without a model.
func (l *lowering) goField(p *Expr, i int) *Expr {
	path, ok := l.modelPath(p.Type, []int{i})
	if !ok {
		return nil
	}
	return l.field(p, path[0])
}

// An address describes a path into the current root value. Loads snapshot the
// value at that path when the load executes, even when a store later changes it.
func (l *lowering) localLoad(env bindings, addr ssa.Value) *Expr {
	if l.pointers && l.valuePointer(addr.Type()) != nil && !isAddress(addr) {
		if p := l.value(env, addr); p != nil {
			return l.field(p, pointerValue)
		}
		return nil
	}
	switch a := addr.(type) {
	case *ssa.Parameter:
		if a == l.readOnly || l.p.WritableReceiver && a == l.f.Params[0] {
			return l.contents(env, a)
		}
	case *ssa.Alloc:
		return l.contents(env, a)
	case *ssa.Call, *ssa.Extract:
		if l.structs[a] != 0 {
			return env[a]
		}
	case *ssa.IndexAddr:
		// An element of a slice of structs, as it was when Go took the address.
		if e := env[a]; e != nil && (readsList(e) || l.kept[a]) {
			return e
		}
	case *ssa.FieldAddr:
		if p := l.localLoad(env, a.X); p != nil {
			return l.goField(p, a.Field)
		}
	}
	return nil
}

// contents returns what the variable at root holds now.
func (l *lowering) contents(env bindings, root ssa.Value) *Expr {
	if e := env[root]; e == nil || wrapped(root) == nil {
		return e
	}
	return l.field(env[root], 0)
}

func (l *lowering) updateRecord(p *Expr, path []int, val *Expr) *Expr {
	if len(path) == 0 {
		if val.Type != p.Type {
			return nil
		}
		return val
	}
	fields := l.p.Records[p.Type].Fields
	i := path[0]
	if i < 0 || i >= len(fields) {
		return nil
	}
	if fields[i].Name == "_" {
		return p
	}
	child := l.updateRecord(l.field(p, i), path[1:], val)
	if child == nil {
		return nil
	}
	args := make([]*Expr, len(fields))
	for j := range args {
		args[j] = l.field(p, j)
	}
	args[i] = child
	return &Expr{Op: "struct", Type: p.Type, Args: args}
}

func (l *lowering) localStore(env bindings, addr ssa.Value, val *Expr) bool {
	root, path := addressPath(addr)
	switch a := root.(type) {
	case *ssa.Parameter:
		if !l.p.WritableReceiver || a != l.f.Params[0] {
			return false
		}
	case *ssa.Alloc:
	default:
		if l.structs[root] == 0 {
			return false
		}
	}
	if env[root] == nil {
		return false
	}
	path, ok := l.modelPath(env[root].Type, path)
	if !ok {
		return false
	}
	next := l.updateRecord(env[root], path, val)
	if next == nil {
		return false
	}
	env[root] = next
	return true
}

// Capture a store to any receiver field, but never a store to a local copy.
func (l *lowering) recordStore(env bindings, v *ssa.Store, stores *[]ReceiverStore) error {
	val := l.value(env, v.Val)
	if m, ok := v.Val.(*ssa.MakeMap); ok && l.fieldMaps {
		if !settled(m, v) {
			return l.fail(v, changesHeldMap).because(errMapChanged)
		}
		val = l.newMap(env, m)
	}
	if l.heldMaps && isGoMap(v.Val.Type()) {
		if _, field := v.Addr.(*ssa.FieldAddr); field {
			if val = l.heldMapStore(env, v.Val); val == nil {
				return l.fail(v, "assignment of a map to a struct field, which needs a new map or nil")
			}
		}
	}
	val, err := l.storedWithNil(env, v, val)
	if err != nil {
		return err
	}
	return l.storeField(env, v, v.Addr, val, stores)
}

func (l *lowering) storeField(env bindings, v ssa.Instruction, addr ssa.Value, val *Expr, stores *[]ReceiverStore) error {
	var path []int
	if l.p.WritableReceiver {
		var ok bool
		if path, ok = l.modelPath(l.p.Inputs[0], receiverPath(addr, l.f.Params[0])); !ok {
			return l.fail(v, "store to a field that is not modeled").because(errors.Join(errStore, errUnmodeled))
		}
		t := l.p.Inputs[0]
		for _, i := range path {
			fields := l.p.Records[t].Fields
			if !l.work.charge(len(fields), maxIRSize) {
				return l.fail(v, "excessive receiver snapshot expansion").because(errLimit)
			}
			t = fields[i].Type
		}
	}
	if val != nil && len(path) > 0 && l.p.sharedArray(val.Type) {
		return l.fail(v, "store to an array that a slice in the receiver may share").because(errStore)
	}
	if val == nil || !l.localStore(env, addr, val) {
		return l.localStorage(v)
	}
	if len(path) > 0 {
		store := ReceiverStore{Field: path[0], Value: val}
		if len(path) > 1 {
			store.Path = path[1:]
		}
		*stores = append(*stores, store)
	} else if root, path := addressPath(addr); l.structs[root] != 0 {
		path, _ = l.modelPath(env[root].Type, path) // localStore checked it.
		*stores = append(*stores, ReceiverStore{Local: l.structs[root], Path: path, Value: val})
	}
	return nil
}

// Use immutable expressions for every snapshot. In particular, a store
// on one path must never mutate the environment retained on another.
func (l *lowering) localRecord(env bindings, inst ssa.Instruction) bool {
	switch v := inst.(type) {
	case *ssa.Alloc:
		// A local declared inside a loop starts at zero on every pass. One that
		// keeps its value between passes has no slot, so planning rejects it.
		if l.header != nil && l.unchangedCopy(v) != nil {
			env[v] = l.zeroRecord(l.modelOf(v))
			return env[v] != nil
		}
		perPass := l.loops != nil && !l.p.Writable && (!v.Heap && localAccesses(v, true) || l.shared[v])
		if l.header != nil && !perPass && l.structs[v] == 0 || !localAccesses(v, true) && l.structs[v] == 0 && !l.shared[v] && !boxedLocal(v) {
			// Only the other model has the address of a number or a string.
			if l.graph != nil && valuePointer(v.Type()) != nil && structPointer(v.Type()) == nil {
				l.graph.refused = true
			}
			return false
		}
		if t := l.modelOf(v); l.shared[v] && carried(t) {
			env[v] = zeroLiteral(t) // A number or string whose address is kept.
		} else {
			env[v] = l.zeroRecord(t)
		}
		return env[v] != nil
	case *ssa.FieldAddr:
		// The address of a whole nested record is also a valid load.
		return l.localLoad(env, v) != nil
	case *ssa.UnOp:
		env[v] = l.localLoad(env, v.X)
		return env[v] != nil
	case *ssa.Field:
		p := l.value(env, v.X)
		if p == nil {
			return false
		}
		env[v] = l.goField(p, v.Field)
		return env[v] != nil
	default:
		return false
	}
}

// mapField reports whether the struct holder can have a field of map type t.
func (l *lowering) mapField(holder, t types.Type) bool {
	s := l.skips
	if s == nil {
		s = &skipSet{values: l.pointers, fieldRules: fieldRules{variants: l.variants}}
	}
	return s.mapField(holder, t)
}
