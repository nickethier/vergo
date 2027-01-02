package core

import (
	"errors"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A method can write to a map in a field of its struct, as a cache does. Go
// writes to the map that the field leads to, so every other name of that map
// sees the change. The model keeps the contents of the map in the field instead,
// and a write replaces them. That is right only while no other name of the map
// is in use, and mapUses checks this for the whole call graph.
//
// A write to a nil map panics, so this model also says whether a map is nil. The
// field is a struct of two parts: Made says that the map is not nil.
//
// Vergo uses this model only for a function that has no other.

const (
	heldMapName = "HeldMap"

	HeldMapsAssumptionKey = "held_maps"
	HeldMapsAssumption    = "A map in a struct field is modeled as Made and Entries. Entries is the list of its entries, in which the first one with a key counts. The map is nil if Made is false. The order of the list says nothing about the order of a range loop in Go. Vergo checked that nothing else in the checked code uses a map that the code writes to."
)

const (
	heldMade    = 0
	heldEntries = 1
)

// heldMapKey names the schema of a field with a map of type t.
func heldMapKey(t string) string { return "record:" + t + "." + heldMapName }

func heldMapLayout(t string) Record {
	return Record{Name: heldMapName, Fields: []Field{{"Made", "bool"}, {"Entries", t}}}
}

// heldMap reports whether t is the schema of a map in a field.
func (p *Program) heldMap(t string) bool {
	r := p.Records[t]
	return r.Name == heldMapName && len(r.Fields) == 2 && t == heldMapKey(r.Fields[heldEntries].Type)
}

func (p *Program) hasHeldMaps() bool {
	for t := range p.Records {
		if p.heldMap(t) {
			return true
		}
	}
	return slices.ContainsFunc(p.Callees, (*Program).hasHeldMaps)
}

// heldMapField returns the schema of a field of map type t.
func (l *lowering) heldMapField(t types.Type) string {
	typ := l.argument(t)
	if !isMap(typ) {
		return ""
	}
	key := heldMapKey(typ)
	if l.p.Records == nil {
		l.p.Records = map[string]Record{}
	}
	l.p.Records[key] = heldMapLayout(typ)
	return key
}

// withHeldMaps lowers f again in the model above. err says why the others failed.
func (g *graph) withHeldMaps(f *ssa.Function, err error, args ...types.Type) (*Program, error) {
	if g.heldMaps || g.pointers || g.values || g.lends || f.Pkg == nil {
		return nil, err
	}
	uses := findMapUses(f, g.code(), false)
	uses.rule = g.rule
	if !uses.needed() {
		return nil, err
	}
	if problem := uses.check(); problem != nil {
		return nil, problem
	}
	other := g.fresh()
	other.fieldMaps, other.heldMaps, other.rule = true, true, g.rule
	other.readOnly.concrete = g.readOnly.concrete
	other.variants, other.errors, other.fieldParts = g.variants, g.errors, g.fieldParts
	p, second := other.checked(f, args...)
	g.refused, g.missedPart = g.refused || other.refused, g.missedPart || other.missedPart
	if second != nil {
		return nil, second
	}
	return p, nil
}

// fieldOfMap returns the address of the field that v was loaded from, if v is a
// map.
func fieldOfMap(v ssa.Value) *ssa.FieldAddr {
	load, ok := v.(*ssa.UnOp)
	if !ok || load.Op != token.MUL || !isGoMap(load.Type()) {
		return nil
	}
	addr, _ := load.X.(*ssa.FieldAddr)
	return addr
}

func isGoMap(t types.Type) bool {
	_, ok := types.Unalias(t).Underlying().(*types.Map)
	return ok
}

// writtenMap returns the map that inst writes to, or nil.
func writtenMap(inst ssa.Instruction) ssa.Value {
	switch v := inst.(type) {
	case *ssa.MapUpdate:
		return v.Map
	case ssa.CallInstruction:
		if b, ok := v.Common().Value.(*ssa.Builtin); ok && (b.Name() == "delete" || b.Name() == "clear") && isGoMap(v.Common().Args[0].Type()) {
			return v.Common().Args[0]
		}
	}
	return nil
}

// mapUses checks how the call graph of root uses the maps in struct fields. The
// types in written are those of maps that some code changes through a field. All
// rules are about maps of these types, because no other map ever changes after a
// struct holds it.
type mapUses struct {
	root    *ssa.Function
	code    []*ssa.Function
	written []*types.Map
	tested  bool // Some code asks whether a map in a field is nil.
	generic bool
	rule    bool                   // Nobody sees the arguments of the root after it returns.
	writes  map[*ssa.Function]bool // functions that reach a write or replace a map

	inner        bool // Maps in maps can change too, see inner_maps.go.
	changesInner bool // The code changes one.
	changed      map[*ssa.Function][]ssa.Instruction
}

func findMapUses(root *ssa.Function, code *codeIndex, inner bool) *mapUses {
	u := &mapUses{root: root, inner: inner, writes: map[*ssa.Function]bool{}, changed: map[*ssa.Function][]ssa.Instruction{}}
	u.code, _ = code.reachable(root, root.Pkg.Pkg)
	for _, f := range u.code {
		u.generic = u.generic || f.Signature.TypeParams().Len()+f.Signature.RecvTypeParams().Len() != 0
		for inst := range instructions(f) {
			if m := writtenMap(inst); m != nil {
				if _, local := m.(*ssa.MakeMap); !local {
					t, ok := m.Type().Underlying().(*types.Map)
					if !ok {
						// A map type parameter still has its interface constraint.
						// Leave this graph to the copy with concrete types.
						u.generic = true
						return u
					}
					if !u.isWritten(t) {
						u.written = append(u.written, t)
					}
				}
			}
			if v, ok := inst.(*ssa.BinOp); ok && isGoMap(v.X.Type()) && (fieldOfMap(v.X) != nil || fieldOfMap(v.Y) != nil) {
				u.tested = true
			}
		}
	}
	if inner {
		u.addInner()
	}
	if !u.needed() {
		return u
	}
	// A function writes if it does so itself, or calls one that does.
	for changed := true; changed; {
		changed = false
		for _, f := range u.code {
			if !u.writes[f] && u.anyWrite(f) {
				u.writes[f], changed = true, true
			}
		}
	}
	return u
}

func instructions(f *ssa.Function) func(func(ssa.Instruction) bool) {
	return func(yield func(ssa.Instruction) bool) {
		for _, b := range f.Blocks {
			for _, inst := range b.Instrs {
				if !yield(inst) {
					return
				}
			}
		}
	}
}

func (u *mapUses) needed() bool { return len(u.written) != 0 || u.tested }

func (u *mapUses) isWritten(t types.Type) bool {
	m, ok := types.Unalias(t).Underlying().(*types.Map)
	return ok && slices.ContainsFunc(u.written, func(w *types.Map) bool { return types.Identical(w, m) })
}

func (u *mapUses) anyWrite(f *ssa.Function) bool {
	for inst := range instructions(f) {
		if u.writesMap(inst) {
			return true
		}
	}
	return false
}

// writesMap reports whether inst may change a map in a field, or put another map
// there. Code from outside changes nothing, see UnknownCallsKey, but a function
// value can be one from this call graph.
func (u *mapUses) writesMap(inst ssa.Instruction) bool {
	if m := writtenMap(inst); m != nil {
		made, local := m.(*ssa.MakeMap)
		return (!local || u.isInner(m.Type()) && elementOf(made)) && u.isWritten(m.Type())
	}
	switch v := inst.(type) {
	case *ssa.Store:
		return u.maps(v.Val.Type()) != 0
	case ssa.CallInstruction:
		if _, builtin := v.Common().Value.(*ssa.Builtin); builtin {
			return false
		}
		callee := v.Common().StaticCallee()
		if callee == nil {
			return !v.Common().IsInvoke()
		}
		if callee.Origin() != nil {
			callee = callee.Origin()
		}
		return u.writes[callee]
	}
	return false
}

// maps counts the maps of the written types that a value of type t holds itself.
// A slice, map or pointer in t can lead to any number, which counts as two.
func (u *mapUses) maps(t types.Type) int { return u.count(t, false, map[types.Type]bool{}) }

// reached also follows t if it is a pointer.
func (u *mapUses) reached(t types.Type) int {
	if ptr, ok := types.Unalias(t).Underlying().(*types.Pointer); ok {
		t = ptr.Elem()
	}
	return u.count(t, true, map[types.Type]bool{})
}

func (u *mapUses) count(t types.Type, follow bool, seen map[types.Type]bool) int {
	t = types.Unalias(t)
	if u.isWritten(t) {
		return 1
	}
	many := func(elem types.Type) int {
		if !follow || seen[t] {
			return 0
		}
		seen[t] = true
		if u.count(elem, true, seen) != 0 {
			return 2
		}
		return 0
	}
	switch v := t.Underlying().(type) {
	case *types.Struct:
		n := 0
		for f := range v.Fields() {
			n += u.count(f.Type(), follow, seen)
		}
		return n
	case *types.Array:
		return 2 * u.count(v.Elem(), follow, seen)
	case *types.Pointer:
		return many(v.Elem())
	case *types.Slice:
		return many(v.Elem())
	case *types.Map:
		if u.inner && u.isWritten(v.Elem()) {
			if follow {
				return 1 // The inner maps have one name each, see InnerMapsAssumption.
			}
			return 0
		}
		return many(v.Elem())
	}
	return 0
}

const (
	sharedHeldMap = "map in a struct field that may have a second name while the code writes to it"
	sameHeldMaps  = "which may be the same map, and the code writes to one"
)

var errSharedMap = errors.New("possible alias of a writable map")

// refusesHeldMap reports whether err says that a map may have two names.
func refusesHeldMap(err error) bool {
	return errors.Is(err, errSharedMap)
}

func (u *mapUses) fail(inst ssa.Instruction, msg string) *instructionError {
	e := (&lowering{f: inst.Parent(), p: &Program{}}).fail(inst, msg)
	e.feature = FeatureMap
	return e
}

func (u *mapUses) check() error {
	at := func(msg string) *instructionError {
		return &instructionError{position: u.root.Prog.Fset.PositionFor(u.root.Pos(), false), code: "unsupported_operation", message: msg, feature: FeatureMap}
	}
	if u.generic {
		return at("generic code that writes to a map in a struct field")
	}
	if u.nested() {
		return at("write to a map that is two levels deep in other maps")
	}
	for _, w := range u.written {
		one := &mapUses{written: []*types.Map{w}, inner: u.inner}
		n := 0
		for _, v := range u.root.Params {
			n += one.reached(v.Type())
		}
		for _, v := range u.root.FreeVars {
			n += one.reached(v.Type())
		}
		if n > 1 {
			return at("the arguments can hold two maps of type " + types.TypeString(w, func(p *types.Package) string { return p.Name() }) + ", " + sameHeldMaps).because(errSharedMap)
		}
	}
	for _, f := range u.code {
		for i, v := range f.Params {
			if u.maps(v.Type()) != 0 && !u.parameter(f, i) {
				return at(sharedHeldMap).because(errSharedMap)
			}
		}
		for _, v := range f.FreeVars {
			if u.maps(v.Type()) != 0 {
				return at(sharedHeldMap).because(errSharedMap)
			}
		}
		for inst := range instructions(f) {
			if err := u.instruction(inst); err != nil {
				return err
			}
		}
		if err := u.order(f); err != nil {
			return err
		}
	}
	return nil
}

// order refuses a statement such as
//
//	return m["a"], c.put("a", 5)
//
// where m came from the field that the method changes. The model reads the map
// first, but Go leaves the order open. unorderedWrite finds such a read only if
// it names the struct.
func (u *mapUses) order(f *ssa.Function) error {
	var reads [][]ast.Node
	var calls []*ssa.Call
	called := map[token.Pos]bool{}
	for inst := range instructions(f) {
		c, isCall := inst.(*ssa.Call)
		if isCall && u.writesMap(c) {
			calls = append(calls, c)
		}
		if isCall {
			if _, builtin := c.Call.Value.(*ssa.Builtin); !builtin {
				called[c.Pos()] = true
				continue
			}
		}
		for _, x := range inst.Operands(nil) {
			if *x != nil && (fieldOfMap(*x) != nil || u.isInner((*x).Type())) && u.isWritten((*x).Type()) && readsMap(inst, *x) {
				reads = append(reads, syntaxAt(f.Syntax(), inst.Pos()))
			}
		}
	}
	for _, c := range calls {
		at := syntaxAt(f.Syntax(), c.Pos())
		for _, r := range reads {
			if !elementSequenced(r, at, c.Pos(), called) {
				return u.fail(c, "Go does not order a map read against a call that may change the map in the same statement").because(errHandover)
			}
		}
	}
	return nil
}

// parameter reports whether nothing else can use the maps in a struct that f
// gets as a value. A rule owns its arguments. Another function gets a copy, and its
// caller sees what it writes, so it may only read, and call only what reads.
func (u *mapUses) parameter(f *ssa.Function, i int) bool {
	v := f.Params[i]
	if isGoMap(v.Type()) {
		if f == u.root {
			return u.inner && u.onlyReads(v) // check has found no other input with such a map.
		}
		return !u.writes[f] && u.unchanged(v, nil)
	}
	if u.writes[f] && !(f == u.root && u.rule) {
		return false
	}
	return f == u.root && u.moved(v) || u.onlyRead(v)
}

// uses lists the instructions that use v.
func usesOf(v ssa.Value) (refs []ssa.Instruction) {
	if v.Referrers() == nil {
		return nil
	}
	for _, ref := range *v.Referrers() {
		if _, debug := ref.(*ssa.DebugRef); !debug {
			refs = append(refs, ref)
		}
	}
	return refs
}

// moved reports whether the only use of the struct v stores or returns it, so
// that the maps in it have one name again.
func (u *mapUses) moved(v ssa.Value) bool {
	refs := usesOf(v)
	if len(refs) != 1 {
		return len(refs) == 0
	}
	switch ref := refs[0].(type) {
	case *ssa.Store:
		return ref.Val == v
	case *ssa.Return:
		n := 0
		for _, r := range ref.Results {
			if r == v {
				n++
			}
		}
		return n == 1
	}
	return false
}

// onlyRead reports whether the code only looks at fields of the struct v.
func (u *mapUses) onlyRead(v ssa.Value) bool {
	for _, ref := range usesOf(v) {
		field, ok := ref.(*ssa.Field)
		if !ok {
			return false
		}
		switch {
		case u.isWritten(field.Type()):
			for _, use := range usesOf(field) {
				if !u.reads(use, field) {
					return false
				}
			}
		case u.maps(field.Type()) != 0 && !u.onlyRead(field):
			return false
		}
	}
	return true
}

// unchanged reports whether the code only reads the map v, and nothing in the same
// function changes a map after at.
func (u *mapUses) unchanged(v ssa.Value, at ssa.Instruction) bool {
	for _, w := range u.changes(v.Parent()) {
		if at == nil || follows(w, at, nil) {
			return false
		}
	}
	return u.onlyReads(v)
}

// onlyReads reports whether the code only reads the map v.
func (u *mapUses) onlyReads(v ssa.Value) bool {
	for _, ref := range usesOf(v) {
		if r, ok := ref.(*ssa.Range); (!ok || r.X != v) && !u.reads(ref, v) {
			return false
		}
	}
	return true
}

// reads reports whether inst only reads the map m. It can be a call of a function
// that writes to no map. For its parameters, see parameter.
func (u *mapUses) reads(inst ssa.Instruction, m ssa.Value) bool {
	if c, ok := inst.(*ssa.Call); ok && !c.Call.IsInvoke() && c.Call.Value != m {
		switch mapHelper(c) {
		case copyKeys, sortKeys, madeKeys:
			return true
		case copyValues, sortValues, madeValues:
			return u.reached(m.Type().Underlying().(*types.Map).Elem()) == 0
		case copyEntries, fillMade, fillClone:
			return c.Call.Args[0] != m && u.reached(m.Type().Underlying().(*types.Map).Elem()) == 0
		}
		if f := c.Call.StaticCallee(); f != nil {
			return f.Origin() == nil && slices.Contains(u.code, f) && !u.writes[f]
		}
	}
	return readsMap(inst, m)
}

// readsMap reports whether inst reads the map m and keeps no name for it.
func readsMap(inst ssa.Instruction, m ssa.Value) bool {
	switch v := inst.(type) {
	case *ssa.Lookup:
		return v.X == m
	case *ssa.BinOp:
		return true // a comparison with nil
	case *ssa.Call:
		b, ok := v.Call.Value.(*ssa.Builtin)
		return ok && b.Name() == "len"
	}
	return false
}

// instruction checks the value that inst makes, and the variable it reads.
func (u *mapUses) instruction(inst ssa.Instruction) error {
	shared := func() error { return u.fail(inst, sharedHeldMap).because(errSharedMap) }
	if c, ok := inst.(*ssa.Call); ok && (!slices.Contains([]string{"", copyKeys, sortKeys, madeKeys}, mapHelper(c)) || c.Call.StaticCallee() != nil && isCloneStand(c.Call.StaticCallee())) {
		for _, x := range c.Call.Args {
			if inner := innerMapOf(x.Type()); inner != nil && u.isWritten(inner) {
				return shared() // The copy holds the same inner maps.
			}
		}
	}
	if c, ok := inst.(ssa.CallInstruction); ok {
		if _, direct := inst.(*ssa.Call); !direct && u.writesMap(inst) {
			return shared() // defer or go
		}
		// Unknown code can return the same map twice.
		if c.Common().StaticCallee() == nil {
			for v := range c.Common().Signature().Results().Variables() {
				if u.reached(v.Type()) != 0 {
					return shared()
				}
			}
		}
	}
	for _, x := range inst.Operands(nil) {
		if g, ok := (*x).(*ssa.Global); ok && u.reached(g.Type()) != 0 {
			return shared()
		}
	}
	v, ok := inst.(ssa.Value)
	if !ok {
		return nil
	}
	if m, ok := v.(*ssa.MakeMap); ok {
		if !u.isWritten(m.Type()) || u.isInner(m.Type()) && elementOf(m) && u.innerMade(m) || (!u.isInner(m.Type()) || !elementOf(m)) && u.stored(m) {
			return nil
		}
		return shared()
	}
	if u.isWritten(v.Type()) {
		switch x := v.(type) {
		case *ssa.Field:
			return nil // onlyRead has checked it with its struct.
		case *ssa.UnOp:
			if fieldOfMap(x) != nil && u.current(x) {
				return nil
			}
		case *ssa.Call:
			if u.unchanged(v, x) {
				return nil
			}
		case *ssa.Lookup, *ssa.Extract, *ssa.Phi:
			if u.isInner(v.Type()) && u.innerSource(v) && u.innerName(v) {
				return nil
			}
		}
		return shared()
	}
	if tuple, ok := v.Type().(*types.Tuple); ok {
		for x := range tuple.Variables() {
			if u.maps(x.Type()) != 0 {
				for _, ref := range usesOf(v) {
					if _, ok := ref.(*ssa.Extract); !ok {
						return shared()
					}
				}
			}
		}
		// Each part has one name only if one instruction takes it out.
		taken := map[int]bool{}
		for _, ref := range usesOf(v) {
			if x, ok := ref.(*ssa.Extract); ok && u.maps(x.Type()) != 0 {
				if taken[x.Index] {
					return shared()
				}
				taken[x.Index] = true
			}
		}
		return nil
	}
	if u.maps(v.Type()) == 0 {
		return nil
	}
	switch x := v.(type) {
	case *ssa.Field:
		return nil // See onlyRead.
	case *ssa.Call, *ssa.Extract:
		if u.moved(v) || u.onlyRead(v) {
			return nil
		}
	case *ssa.UnOp:
		if x.Op == token.MUL && (u.moved(v) && u.lastUse(x) || u.lentToReader(x)) {
			return nil
		}
	}
	return shared()
}

// stored reports whether a new map gets at most one other name, that of a field,
// and is used no more under its own after that.
func (u *mapUses) stored(m *ssa.MakeMap) bool {
	var at *ssa.Store
	for _, ref := range usesOf(m) {
		if s, ok := ref.(*ssa.Store); ok {
			if at != nil {
				return false
			}
			at = s
		}
	}
	if at == nil {
		return true
	}
	if _, ok := at.Addr.(*ssa.FieldAddr); !ok {
		return false
	}
	for _, ref := range usesOf(m) {
		if ref == ssa.Instruction(at) {
			// The loop may not store the same map again.
			if follows(at, at, m.Block()) {
				return false
			}
			continue
		}
		if !u.reads(ref, m) && writtenMap(ref) != ssa.Value(m) || follows(ref, at, m.Block()) {
			return false
		}
		if w, ok := ref.(*ssa.MapUpdate); ok && (w.Key == ssa.Value(m) || w.Value == ssa.Value(m)) {
			return false
		}
	}
	return true
}

// current reports whether the field that load reads holds the same map, with the
// contents that the model gives it, at each use of load.
func (u *mapUses) current(load *ssa.UnOp) bool {
	b := load.Block()
	start := slices.Index(b.Instrs, ssa.Instruction(load))
	for _, ref := range usesOf(load) {
		if r, ok := ref.(*ssa.Range); ok && !slices.ContainsFunc(u.changes(load.Parent()), func(w ssa.Instruction) bool { return follows(w, load, nil) }) {
			if r.X != ssa.Value(load) {
				return false
			}
			continue
		}
		if !u.reads(ref, load) && writtenMap(ref) != ssa.Value(load) {
			return false
		}
		end := slices.Index(b.Instrs, ref)
		if ref.Block() != b || end < start {
			return false
		}
		for _, between := range b.Instrs[start+1 : end] {
			if u.writesMap(between) && writtenMap(between) != ssa.Value(load) {
				return false
			}
			if v, ok := between.(*ssa.UnOp); ok && u.maps(v.Type()) != 0 && !u.isWritten(v.Type()) {
				return false // A copy of the struct also holds the map.
			}
		}
	}
	return true
}

// lastUse reports whether nothing uses the local variable that load copies after
// that, so that the copy takes its place.
func (u *mapUses) lastUse(load *ssa.UnOp) bool {
	a, ok := load.X.(*ssa.Alloc)
	if !ok {
		return false
	}
	var gone func(addr ssa.Value) bool
	gone = func(addr ssa.Value) bool {
		for _, ref := range usesOf(addr) {
			if ref == ssa.Instruction(load) {
				if follows(load, load, a.Block()) {
					return false
				}
				continue
			}
			if follows(ref, load, a.Block()) {
				return false
			}
			switch v := ref.(type) {
			case *ssa.FieldAddr:
				if !gone(v) {
					return false
				}
			case *ssa.UnOp:
			case *ssa.Store:
				if v.Addr != addr {
					return false
				}
			case *ssa.Call:
				if v.Call.StaticCallee() == nil {
					return false
				}
			default:
				return false
			}
		}
		return true
	}
	return gone(a)
}

// lentToReader reports whether the copy of a struct goes only to one call, whose
// function reads it and writes to no map.
func (u *mapUses) lentToReader(load *ssa.UnOp) bool {
	refs := usesOf(load)
	if len(refs) != 1 {
		return false
	}
	c, ok := refs[0].(*ssa.Call)
	if !ok || c.Call.StaticCallee() == nil {
		return false
	}
	callee := c.Call.StaticCallee()
	if !slices.Contains(u.code, callee) || u.writes[callee] {
		return false
	}
	// The arguments after this one can still change the map before the call.
	b := load.Block()
	if c.Block() != b {
		return false
	}
	start, end := slices.Index(b.Instrs, ssa.Instruction(load)), slices.Index(b.Instrs, ssa.Instruction(c))
	return !slices.ContainsFunc(b.Instrs[start+1:end], u.writesMap)
}

// heldMapStep lowers the instructions that read or change a map in a field.
func (l *lowering) heldMapStep(b *ssa.BasicBlock, j int, env bindings, checks []*Expr, stores *[]ReceiverStore) (n *Node, handled bool, err error) {
	inst := b.Instrs[j]
	if l.innerMaps {
		if n, handled, err := l.innerMapStep(b, j, env, checks, stores); n != nil || handled || err != nil {
			return n, handled, err
		}
	}
	switch v := inst.(type) {
	case *ssa.UnOp:
		if fieldOfMap(v) == nil {
			return nil, false, nil
		}
		held := l.localLoad(env, v.X)
		if held == nil || !l.p.heldMap(held.Type) {
			return nil, false, nil
		}
		env[v], env[heldAt{v}] = l.field(held, heldEntries), held
		return nil, true, nil
	case *ssa.Field:
		if !isGoMap(v.Type()) {
			return nil, false, nil
		}
		held := l.heldValue(env, v)
		if held == nil {
			return nil, false, nil
		}
		env[v] = l.field(held, heldEntries)
		return nil, true, nil
	case *ssa.BinOp:
		if !isGoMap(v.X.Type()) || v.Op != token.EQL && v.Op != token.NEQ {
			return nil, false, nil
		}
		x := v.X
		if nilConstant(x) {
			x = v.Y
		} else if !nilConstant(v.Y) {
			return nil, false, nil
		}
		held := l.heldValue(env, x)
		if held == nil {
			return nil, false, nil
		}
		env[v] = l.field(held, heldMade)
		if v.Op == token.EQL {
			env[v] = &Expr{Op: "!", Type: "bool", Args: []*Expr{env[v]}}
		}
		return nil, true, nil
	}
	m := writtenMap(inst)
	if m == nil {
		return nil, false, nil
	}
	addr := fieldOfMap(m)
	if addr == nil {
		return nil, false, nil
	}
	held := l.localLoad(env, addr)
	if held == nil || !l.p.heldMap(held.Type) {
		return nil, false, nil
	}
	entries := l.field(held, heldEntries)
	t := entries.Type
	replace := func(path bindings, made, entries *Expr, stores *[]ReceiverStore) error {
		val := &Expr{Op: "struct", Type: held.Type, Args: []*Expr{made, entries}}
		if err := l.storeField(path, inst, addr, val, stores); err != nil {
			return err
		}
		path[m] = entries
		return nil
	}
	switch v := inst.(type) {
	case *ssa.Call:
		made := l.field(held, heldMade) // A nil map stays nil, and an empty one does not become nil.
		if len(v.Call.Args) == 1 {
			return nil, true, replace(env, made, &Expr{Op: "const", Type: t, Value: "[]"}, stores)
		}
		key := l.value(env, v.Call.Args[1])
		if key == nil {
			return nil, true, l.fail(v, "unresolved map key")
		}
		return nil, true, replace(env, made, &Expr{Op: "map-delete", Type: t, Args: []*Expr{entries, key}}, stores)
	case *ssa.MapUpdate:
		key, elem := l.value(env, v.Key), l.value(env, v.Value)
		if l.innerMaps && innerMapOf(m.Type()) != nil {
			var link func(bindings)
			if elem, link, err = l.innerElement(env, v); err != nil {
				return nil, true, err
			}
			outer := replace
			replace = func(path bindings, made, entries *Expr, stores *[]ReceiverStore) error {
				if err := outer(path, made, entries, stores); err != nil {
					return err
				}
				link(path)
				return nil
			}
		}
		if key == nil || elem == nil {
			return nil, true, l.fail(v, "unresolved map entry")
		}
		next := &Expr{Op: "map-entry", Type: t, Args: []*Expr{key, elem, entries}}
		cond := l.field(held, heldMade)
		if cond.Op == "const" && cond.Value == "true" {
			return nil, true, replace(env, boolLiteral(true), next, stores)
		}
		fault := func(n *Node) *Node {
			l.p.locations.exits[n] = l.site(v)
			return n
		}
		if cond.Op == "const" {
			return fault(&Node{Kind: "panic", Checks: checks, ReceiverStores: *stores}), true, nil
		}
		if !l.work.charge(1, maxIRSize) {
			return nil, true, l.fail(v, "excessive path expansion").because(errLimit)
		}
		n, err := walkBranch(&Node{Checks: checks, ReceiverStores: *stores}, cond, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
			if edge == 1 {
				return fault(&Node{Kind: "panic"}), nil
			}
			var stores []ReceiverStore
			if err := replace(path, boolLiteral(true), next, &stores); err != nil {
				return nil, err
			}
			return l.walkTail(b, j+1, path, nil, stores)
		})
		return n, true, err
	}
	return nil, true, l.fail(inst, "unsupported write to a map in a struct field")
}

// heldAt is the key in bindings of both parts of the map that a load found in a
// field. The field can get another map later, and the loaded one stays the same.
type heldAt struct{ ssa.Value }

// heldValue returns both parts of the map that v came from. It returns nil if the
// path does not know them, as in a loop after the load.
func (l *lowering) heldValue(env bindings, v ssa.Value) *Expr {
	held, inner := l.innerHeld(env, v)
	if inner {
		return held
	}
	if fieldOfMap(v) != nil {
		held = env[heldAt{v}]
	} else if f, ok := v.(*ssa.Field); ok {
		if p := l.value(env, f.X); p != nil {
			held = l.goField(p, f.Field)
		}
	}
	if held == nil || !l.p.heldMap(held.Type) {
		return nil
	}
	return held
}

// enterRule walks the body of a rule. Made and Entries can disagree in an input:
// no map is nil and has entries. Such a value stands for nil here, so that a rule
// never has to say anything about it.
func (l *lowering) enterRule(env bindings) (*Node, error) {
	const most = 3 // Each map doubles the number of paths.
	type place struct {
		root ssa.Value
		path []int
	}
	var places []place
	var find func(root ssa.Value, e *Expr, path []int)
	find = func(root ssa.Value, e *Expr, path []int) {
		if l.p.heldMap(e.Type) {
			if len(places) < most {
				places = append(places, place{root, path})
			}
			return
		}
		for i := range l.p.Records[e.Type].Fields {
			find(root, l.field(e, i), append(slices.Clip(path), i))
		}
	}
	for _, v := range l.f.Params {
		if e := env[v]; e != nil {
			find(v, e, nil)
		}
	}
	var split func(env bindings, i int) (*Node, error)
	split = func(env bindings, i int) (*Node, error) {
		if i == len(places) {
			return l.walk(nil, l.f.Blocks[0], env, nil)
		}
		at := places[i]
		held := env[at.root]
		for _, f := range at.path {
			held = l.field(held, f)
		}
		return walkBranch(&Node{}, l.field(held, heldMade), env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
			known := l.zeroRecord(held.Type)
			if edge == 0 {
				known = &Expr{Op: "struct", Type: held.Type, Args: []*Expr{boolLiteral(true), l.field(held, heldEntries)}}
			}
			path[at.root] = l.updateRecord(path[at.root], at.path, known)
			return split(path, i+1)
		})
	}
	return split(env, 0)
}

// heldMapStore returns the model of a map that the code puts in a field.
func (l *lowering) heldMapStore(env bindings, v ssa.Value) *Expr {
	t := l.heldMapField(v.Type())
	if t == "" {
		return nil
	}
	if nilConstant(v) {
		return l.zeroRecord(t)
	}
	m, ok := v.(*ssa.MakeMap)
	if !ok || l.cloned(m) != nil {
		return nil // The result of maps.Clone can be nil.
	}
	entries := l.newMap(env, m)
	if entries == nil {
		return nil
	}
	return &Expr{Op: "struct", Type: t, Args: []*Expr{boolLiteral(true), entries}}
}
