package core

import (
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"reflect"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A call graph that never writes through a pointer cannot tell two pointers to
// the same variable from pointers to equal ones, unless it compares them. So the
// model of such a graph treats a pointer as a value: a flag that says whether it
// is non-nil, and what it points to. The value behind a nil pointer means
// nothing, and Validate checks that no path reads it. Vergo uses this model
// when it cannot describe the root in any other way.

const (
	PointerValuesAssumptionKey = "pointer_values"
	PointerValuesAssumption    = "A pointer is modeled as two fields, NonNil and Value. Value is what the pointer points to, and means nothing when NonNil is false. Nothing else may change what the function can reach through a pointer during the call. The model does not say whether two pointers are the same. Allocation succeeds."
)

const (
	pointerFlag  = 0 // the field NonNil
	pointerValue = 1 // the field Value
)

func pointerLayout(name, value string) Record {
	return Record{Name: name + "Pointer", Pointer: true, Fields: []Field{{"NonNil", "bool"}, {"Value", value}}}
}

// pointerValues reports whether the call graph of p has pointers as values.
func (p *Program) pointerValues() bool {
	for _, r := range p.Records {
		if r.Pointer {
			return true
		}
	}
	return slices.ContainsFunc(p.Callees, (*Program).pointerValues)
}

// pointerKey names the schema of a pointer to a value of type t.
func pointerKey(t string) string { return "record:*" + strings.TrimPrefix(t, "record:") }

// pointerRecord names the schema of a pointer to t. Pointers to different number
// types with the same model share one.
func (l *lowering) pointerRecord(t types.Type) string {
	name := primitive(t)
	if name == "" {
		name = t.(*types.Named).Obj().Name()
	}
	if l.skips.linkedStruct(t) {
		return l.linkedPointer(t, name)
	}
	// The record can be under construction, if a slice in it leads back to it.
	value := l.typ(t)
	if value == "" {
		return ""
	}
	key := pointerKey(value)
	if l.p.Records == nil {
		l.p.Records = make(map[string]Record)
	}
	l.p.Records[key] = pointerLayout(strings.ToUpper(name[:1])+name[1:], value)
	return key
}

// valuePointer returns what a pointer of type t points to, if the model of
// pointers as values covers it: a struct, a number, a Boolean or a string. It is
// nil for any other type.
func valuePointer(t types.Type) types.Type {
	if named := structPointer(t); named != nil {
		return named
	}
	ptr, ok := types.Unalias(t).(*types.Pointer)
	if !ok {
		return nil
	}
	if _, ok := types.Unalias(ptr.Elem()).Underlying().(*types.Basic); !ok || primitive(ptr.Elem()) == "" {
		return nil
	}
	return types.Unalias(ptr.Elem())
}

// valuePointer also handles pointers to type parameters. A logger from outside is
// no pointer here, see isLogger.
func (l *lowering) valuePointer(t types.Type) types.Type {
	if t = l.resolve(t); l.graph != nil && l.loggers && isLogger(t) {
		return nil
	}
	return valuePointer(t)
}

// usesPointers reports whether f, or a function that it calls, handles a pointer
// that is a value at all.
func usesPointers(f *ssa.Function) bool {
	return findPointers(f, map[*ssa.Function]bool{})
}

func findPointers(f *ssa.Function, seen map[*ssa.Function]bool) bool {
	if f == nil || seen[f] {
		return false
	}
	seen[f] = true
	found := func(t types.Type) bool { return holdsPointer(t, map[types.Type]bool{}) }
	for _, v := range f.Params {
		if found(v.Type()) {
			return true
		}
	}
	for v := range f.Signature.Results().Variables() {
		if found(v.Type()) {
			return true
		}
	}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			if v, ok := inst.(ssa.Value); ok && found(v.Type()) {
				return true
			}
		}
	}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			if c, ok := inst.(ssa.CallInstruction); ok && findPointers(c.Common().StaticCallee(), seen) {
				return true
			}
		}
	}
	return false
}

// holdsPointer reports whether t is a pointer that can be a value, or a struct,
// slice or array with one.
func holdsPointer(t types.Type, seen map[types.Type]bool) bool {
	t = types.Unalias(t)
	if ptr, ok := t.(*types.Pointer); ok {
		if _, ok := types.Unalias(ptr.Elem()).(*types.TypeParam); ok {
			return true // The type argument decides.
		}
	}
	if valuePointer(t) != nil {
		return true
	}
	switch u := t.Underlying().(type) {
	case *types.Slice:
		if seen[t] { // As in type T []T.
			return false
		}
		seen[t] = true
		return holdsPointer(u.Elem(), seen)
	case *types.Array:
		return holdsPointer(u.Elem(), seen)
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok || seen[t] {
		return false
	}
	seen[t] = true
	for f := range st.Fields() {
		if holdsPointer(f.Type(), seen) {
			return true
		}
	}
	return false
}

// reachesStruct reports whether a value of struct type t can lead to a struct
// of type to, directly or through pointers and slices.
func (s *skipSet) reachesStruct(t, to types.Type) bool {
	reached, ok := s.reached[t]
	if !ok {
		if s.reached == nil {
			s.reached = map[types.Type][]types.Type{}
		}
		x := s.code
		if x == nil {
			x = &codeIndex{}
		}
		if x.seen == nil {
			x.seen = map[types.Type]bool{}
		}
		clear(x.seen)
		x.found = x.found[:0]
		s.reach(t, x)
		reached = slices.Clone(x.found)
		s.reached[t] = reached
	}
	return slices.ContainsFunc(reached, func(x types.Type) bool { return types.Identical(x, to) })
}

// reach adds the structs that a value of type t can lead to, with t itself, to x.found.
func (s *skipSet) reach(t types.Type, x *codeIndex) {
	t = types.Unalias(t)
	if x.seen[t] {
		return
	}
	x.seen[t] = true
	if types.IsInterface(t) {
		if key, ok := s.variants.record(t); ok {
			for _, held := range s.variants.types[key] {
				if !s.variants.isApart(key, held) {
					s.reach(pointedTo(held), x)
				}
			}
		}
		return
	}
	if _, ok := t.Underlying().(*types.Struct); ok {
		x.found = append(x.found, t)
		for _, next := range s.code.fieldTypes(t) {
			s.reach(next, x)
		}
	}
}

// fieldTypes lists the structs and interfaces that the fields of struct t hold or
// point to.
func (x *codeIndex) fieldTypes(t types.Type) []types.Type {
	var known map[types.Type][]types.Type
	if x != nil {
		known = x.own.fields
		if named, ok := t.(*types.Named); ok {
			known = x.typeFacts(named).fields
		}
	}
	out, ok := known[t]
	if !ok {
		for f := range t.Underlying().(*types.Struct).Fields() {
			next := pointedTo(f.Type())
			if _, ok := next.Underlying().(*types.Struct); (ok || types.IsInterface(next)) && !slices.Contains(out, next) {
				out = append(out, next)
			}
		}
		if known != nil {
			known[t] = out
		}
	}
	return out
}

// pointedTo returns what t, or an element of the slice t, points to. It returns
// t, or the element, if that is no pointer with a model.
func pointedTo(t types.Type) types.Type {
	t = types.Unalias(t)
	if s, ok := t.Underlying().(*types.Slice); ok {
		t = types.Unalias(s.Elem())
	}
	if named := valuePointer(t); named != nil {
		return named
	}
	return t
}

// pointerSkips returns the rules for skipped fields in a graph where pointers
// are values. A field that leads back to its own struct has no finite model.
func pointerSkips(rules fieldRules) *skipSet {
	return &skipSet{values: true, fieldRules: rules, partial: map[string]bool{}}
}

// models reports whether a record for struct holder can have a field of type t.
func (s *skipSet) models(holder, t types.Type) bool {
	if s.zones && isLocation(t) {
		return true
	}
	if s.values {
		switch t.Underlying().(type) {
		case *types.Slice, *types.Map:
			if s.outside[s.code.recordKey(types.Unalias(holder))] {
				return false
			}
		}
		if s.rule && isTime(holder) {
			return primitive(t) != "" // as in the short definitions of times.go
		}
		if s.linkedStruct(holder) {
			return leadsBack(holder, t) || nodeField(t, nil)
		}
		elem := valuePointer(t)
		if list, ok := t.Underlying().(*types.Slice); ok {
			elem = valuePointer(list.Elem())
			if s.variants.covers(list.Elem()) {
				elem = list.Elem()
			}
		}
		if s.variants.covers(t) {
			elem = t
		}
		if elem != nil {
			return !s.reachesStruct(elem, types.Unalias(holder))
		}
	}
	if !s.values && s.variants.covers(t) {
		return !s.reachesStruct(t, types.Unalias(holder))
	}
	if modeledField(t, s.pointer) || s.maps && s.mapField(holder, t) || s.unknown && isDependency(t) || s.loggers && isLogger(t) || s.parts && (s.maps || !isGoMap(t)) && s.partialElement(t) {
		return true
	}
	if opaqueMap(t) == nil {
		return false
	}
	if !s.bareMaps {
		noteMet(s.meetsOpaque)
	}
	return s.bareMaps
}

// isAddress reports whether v names a place inside another variable, so it is
// never nil once its instruction has run.
func isAddress(v ssa.Value) bool {
	switch v.(type) {
	case *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr:
		return true
	}
	return false
}

// pointerTo returns the model of v if v is a pointer that ordinary
// lowering does not describe.
func (l *lowering) pointerTo(env bindings, v ssa.Value) *Expr {
	if load, ok := v.(*ssa.UnOp); ok && env[v] == nil && l.pointerStable(v) {
		return l.localLoad(env, load.X)
	}
	if !isAddress(v) || l.valuePointer(v.Type()) == nil {
		return nil
	}
	value := l.localLoad(env, v)
	t := l.typ(v.Type())
	if value == nil || t == "" || value.Type != l.p.fields(t)[pointerValue].Type {
		return nil
	}
	return &Expr{Op: "struct", Type: t, Args: []*Expr{boolLiteral(true), value}}
}

// pointerStable reports whether v is reached from a parameter by selecting
// fields and following pointers. Reading it again gives the same value.
func (l *lowering) pointerStable(v ssa.Value) bool {
	if !l.pointers {
		return false
	}
	steps := 0
	for {
		switch x := v.(type) {
		case *ssa.Parameter:
			return steps > 0 && l.locals[x] == "" && l.valuePointer(x.Type()) != nil
		case *ssa.FieldAddr:
			v = x.X
		case *ssa.UnOp:
			if x.Op != token.MUL {
				return false
			}
			v = x.X
		default:
			return false
		}
		steps++
	}
}

// pointerStep lowers what is special about an instruction that uses a pointer.
// It compares a pointer with nil, and it panics where a nil pointer is followed.
func (l *lowering) pointerStep(b *ssa.BasicBlock, j int, env bindings, checks []*Expr, stores []ReceiverStore) (n *Node, handled bool, err error) {
	inst := b.Instrs[j]
	var followed ssa.Value
	switch v := inst.(type) {
	case *ssa.BinOp:
		if l.valuePointer(v.X.Type()) == nil {
			return nil, false, nil
		}
		x := v.X
		if isNil(x) {
			x = v.Y
		} else if !isNil(v.Y) {
			return nil, true, l.fail(v, "comparison of two pointers, whose addresses are not modeled")
		}
		p := l.value(env, x)
		if p == nil {
			return nil, false, nil
		}
		env[v] = l.field(p, pointerFlag)
		if v.Op == token.EQL {
			env[v] = &Expr{Op: "!", Type: "bool", Args: []*Expr{env[v]}}
		}
		return nil, true, nil
	case *ssa.FieldAddr:
		followed = v.X
	case *ssa.UnOp:
		if v.Op != token.MUL {
			return nil, false, nil
		}
		followed = v.X
	default:
		return nil, false, nil
	}
	if l.valuePointer(followed.Type()) == nil || isAddress(followed) {
		return nil, false, nil
	}
	p := l.value(env, followed)
	if p == nil {
		return nil, false, nil
	}
	flag := l.field(p, pointerFlag)
	if nonNil(l.facts, flag) {
		return nil, false, nil
	}
	if flag.Op == "const" {
		n := &Node{Kind: "panic", Checks: checks, ReceiverStores: stores} // The pointer is nil.
		l.p.locations.exits[n] = l.site(inst)
		return n, true, nil
	}
	if !l.work.charge(1, maxIRSize) {
		return nil, true, l.fail(inst, "excessive path expansion").because(errLimit)
	}
	n, err = walkBranch(&Node{Checks: checks, ReceiverStores: stores}, flag, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
		if edge == 1 {
			n := &Node{Kind: "panic"}
			l.p.locations.exits[n] = l.site(inst)
			return n, nil
		}
		facts := l.facts
		defer func() { l.facts = facts }()
		l.facts = learnPointer(facts, flag, true)
		return l.walkTail(b, j, path, nil, nil)
	})
	return n, true, err
}

// nilTest reports whether inst compares p with nil.
func nilTest(inst ssa.Instruction, p ssa.Value) bool {
	v, ok := inst.(*ssa.BinOp)
	return ok && (v.X == p && isNil(v.Y) || v.Y == p && isNil(v.X))
}

// receiverTest returns an instruction that compares the receiver of f with nil.
func receiverTest(f *ssa.Function) ssa.Instruction {
	for _, ref := range *f.Params[0].Referrers() {
		if nilTest(ref, f.Params[0]) {
			return ref
		}
	}
	return nil
}

func isNil(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.Value == nil
}

// learnPointer adds what one side of a branch says about a pointer.
func learnPointer(facts []errorFact, cond *Expr, yes bool) []errorFact {
	for cond != nil && cond.Op == "!" && len(cond.Args) == 1 {
		cond, yes = cond.Args[0], !yes
	}
	if _, _, ok := kindFact(cond); ok {
		return append(slices.Clip(facts), errorFact{cond, yes})
	}
	if cond == nil || cond.Type != "bool" || cond.Op != answerOp && (cond.Op != "field" || cond.ID != pointerFlag) {
		return facts
	}
	return append(slices.Clip(facts), errorFact{cond, yes})
}

// nonNil reports whether a path knows that the flag of a pointer is true.
func nonNil(facts []errorFact, flag *Expr) bool {
	if flag.Op == "const" {
		return flag.Value == "true"
	}
	return slices.ContainsFunc(facts, func(f errorFact) bool { return f.nonNil && reflect.DeepEqual(f.flag, flag) })
}

// Arguments never change, so what every way into a loop knows about them holds
// on each pass.
func loopFacts(known []errorFact, first bool, facts []errorFact) []errorFact {
	var out []errorFact
	for _, f := range facts {
		if !f.nonNil || !argumentPart(f.flag) {
			continue
		}
		if first || nonNil(known, f.flag) {
			out = append(out, f)
		}
	}
	return out
}

func argumentPart(e *Expr) bool {
	if kind, _, ok := kindFact(e); ok {
		e = kind
	}
	for e.Op == "field" && len(e.Args) == 1 && e.Args[0] != nil {
		e = e.Args[0]
	}
	return e.Op == "arg"
}

// findAddresses lists the local variables whose address becomes a pointer value.
// The value holds the contents at that moment, so nothing may change them while
// the pointer is still in use.
func (l *lowering) findAddresses() error {
	l.shared = map[*ssa.Alloc]bool{}
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			a, ok := inst.(*ssa.Alloc)
			if !ok || l.valuePointer(a.Type()) == nil || localAccesses(a, true) || l.variants == nil && boxedLocal(a) {
				continue
			}
			var uses, stores []ssa.Instruction
			if bad := l.addressUses(a, &uses, &stores); bad != nil {
				return l.fail(bad, "unsupported use of the address of a local variable")
			}
			for _, use := range uses {
				for _, store := range stores {
					// n.Next = n makes a list without an end.
					if follows(store, use, a.Block()) || store == use && l.skips != nil && l.skips.links() {
						return l.fail(store, "store to a local variable after its address was used").because(errStore)
					}
				}
			}
			l.shared[a] = true
		}
	}
	return nil
}

const elementOverwritten = "write to a list whose elements have pointers, which can change what they point to"

// keepElement reports whether the address a of an element can be a pointer
// value. The value holds the element at that moment. overwritesElement looks for
// a write that can change it later.
func (l *lowering) keepElement(a *ssa.IndexAddr, list string) bool {
	if !l.pointers || !isSequence(list) || l.valuePointer(a.Type()) == nil {
		return false
	}
	var uses, stores []ssa.Instruction
	if l.addressUses(a, &uses, &stores) != nil || len(stores) != 0 {
		return false
	}
	if l.kept == nil {
		l.kept = map[*ssa.IndexAddr]bool{}
	}
	if l.elements == nil {
		l.elements = map[string]bool{}
	}
	l.kept[a], l.elements[list] = true, true
	return true
}

// overwritesElement reports whether p or a callee stores to a list of one of
// these types, appends to one or sorts one. Two lists can share memory, so such a
// write can change an element of another list.
func (p *Program) overwritesElement(lists map[string]bool, seen map[*Program]bool) bool {
	if len(lists) == 0 || seen[p] {
		return false
	}
	seen[p] = true
	writes := []string{"append", "put", sortedList}
	return p.Writable ||
		visitExpressions(p, func(e *Expr) bool { return slices.Contains(writes, e.Op) && lists[e.Type] }) ||
		slices.ContainsFunc(p.Callees, func(q *Program) bool { return q.overwritesElement(lists, seen) })
}

// addressUses collects the stores to addr and the instructions that keep a
// pointer to it. It returns an instruction that it cannot describe.
func (l *lowering) addressUses(addr ssa.Value, uses, stores *[]ssa.Instruction) ssa.Instruction {
	pointer := l.valuePointer(addr.Type()) != nil
	for _, ref := range *addr.Referrers() {
		switch v := ref.(type) {
		case *ssa.UnOp:
			if v.Op != token.MUL {
				return v
			}
			continue
		case *ssa.FieldAddr:
			if bad := l.addressUses(v, uses, stores); bad != nil {
				return bad
			}
			continue
		case *ssa.IndexAddr:
			if v.X != addr {
				return v
			}
			if bad := l.addressUses(v, uses, stores); bad != nil {
				return bad
			}
			continue
		case *ssa.Store:
			if v.Addr == addr && v.Val != addr {
				*stores = append(*stores, v)
				continue
			}
		case *ssa.Call:
			if v.Call.StaticCallee() == nil {
				if _, builtin := v.Call.Value.(*ssa.Builtin); builtin || l.unknown == nil || !pointer {
					return v
				}
				break // See handovers.go.
			}
			// The callee does not write, so it can only keep the pointer in a
			// result.
			kept := false
			for r := range v.Call.Signature().Results().Variables() {
				kept = kept || holdsPointer(r.Type(), map[types.Type]bool{}) || l.variants != nil && holdsInterface(r.Type(), map[types.Type]bool{})
			}
			if pointer && !kept {
				continue
			}
		case *ssa.MakeInterface:
			if l.variants == nil {
				return v
			}
		case *ssa.MapUpdate:
			if v.Value != addr || v.Key == addr {
				return v
			}
		case *ssa.BinOp, *ssa.Phi, *ssa.Return:
		default:
			return v
		}
		if !pointer {
			return ref
		}
		*uses = append(*uses, ref)
	}
	return nil
}

// follows reports whether store can run after use. If a is not nil, store writes
// to the variable that a makes. Each run of a makes a new one, so a later pass of
// a loop that runs a again does not count.
func follows(store, use ssa.Instruction, made *ssa.BasicBlock) bool {
	from := use.Block()
	if _, phi := use.(*ssa.Phi); !phi && from == store.Block() &&
		slices.Index(from.Instrs, store) > slices.Index(from.Instrs, use) {
		return true
	}
	seen := map[*ssa.BasicBlock]bool{}
	pending := slices.Clone(from.Succs)
	if _, phi := use.(*ssa.Phi); phi {
		pending = []*ssa.BasicBlock{from}
	}
	for len(pending) != 0 {
		b := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if seen[b] || b == made {
			continue
		}
		if b == store.Block() {
			return true
		}
		seen[b] = true
		pending = append(pending, b.Succs...)
	}
	return false
}

// validatePointers checks the layout of each pointer, and that p reads what a
// pointer points to only on a path that found it to be non-nil.
func (b *bodyValidator) validatePointers() error {
	found, frozen := false, true
	for id, r := range b.p.Records {
		if r.Variant {
			found = true
			frozen = frozen && b.p.unchangeable(id, 0)
			if err := validateVariant(id, r); err != nil {
				return err
			}
			continue
		}
		if r.Sealed || r.Trusted || len(r.Types) != 0 || r.Linked && !r.Pointer {
			return fmt.Errorf("invalid record %q", id)
		}
		if !r.Pointer {
			continue
		}
		found, frozen = true, false
		if r.Linked {
			if err := b.p.validateLinked(id, r); err != nil {
				return err
			}
			continue
		}
		if len(r.Fields) != 2 || len(r.Skipped) != 0 || r.Fields[pointerFlag] != (Field{"NonNil", "bool"}) || r.Fields[pointerValue].Name != "Value" {
			return fmt.Errorf("invalid pointer record %q", id)
		}
		value := r.Fields[pointerValue].Type
		s, record := b.p.Records[value]
		if s.Pointer || !record && value != "string" && !scalarType(value) || pointerKey(value) != id {
			return fmt.Errorf("invalid pointer record %q", id)
		}
	}
	if !found {
		return nil
	}
	if b.p.Writable || b.p.hasMemory() || !frozen && (b.p.WritableReceiver || b.p.ReadOnlyReceiver || b.p.localStructs() && b.p.lendsStructs()) {
		return fmt.Errorf("pointers and interfaces are values only where nothing is written")
	}
	for _, block := range b.p.Blocks {
		if err := b.pointerReads(block.Body, nil, 0, nil); err != nil {
			return err
		}
	}
	var entry []errorFact
	first := true
	if err := b.pointerReads(b.p.Entry, nil, 0, func(facts []errorFact) {
		entry, first = loopFacts(entry, first, facts), false
	}); err != nil {
		return fmt.Errorf("entry: %w", err)
	}
	if b.p.Step == nil {
		return nil
	}
	if err := b.pointerReads(b.p.Step, entry, 0, nil); err != nil {
		return fmt.Errorf("step: %w", err)
	}
	return nil
}

// unchangeable reports whether nothing can change what a value of type t holds:
// no pointer, slice or map leads from it to memory that another name reaches. A
// copy of such a value then stays the same while the function changes a struct.
func (p *Program) unchangeable(t string, depth int) bool {
	r, ok := p.Records[t]
	if !ok {
		return t == "string" || t == errorFlag || scalarType(t)
	}
	return depth < maxIRDepth && !r.Pointer && !slices.ContainsFunc(r.Fields, func(f Field) bool { return !p.unchangeable(f.Type, depth+1) })
}

func (b *bodyValidator) pointerReads(n *Node, facts []errorFact, depth int, next func([]errorFact)) error {
	seen := map[*Expr]bool{}
	answers := b.p.readsAnswers()
	known := facts
	var visit func(*Expr, int) error
	visit = func(e *Expr, d int) error {
		if e == nil || seen[e] {
			return nil
		}
		seen[e] = true
		if err := b.charge(1, d); err != nil {
			return err
		}
		if e.Op == "field" && e.ID == pointerValue && b.p.Records[e.Args[0].Type].Pointer {
			p := e.Args[0]
			flag := &Expr{Op: "field", Type: "bool", ID: pointerFlag, Args: []*Expr{p}}
			if p.Op == "struct" {
				flag = p.Args[pointerFlag]
			}
			if !nonNil(known, flag) {
				return fmt.Errorf("a pointer is followed where it may be nil")
			}
		}
		if e.Op == "field" && b.p.Records[e.Args[0].Type].Variant {
			if r := b.p.Records[e.Args[0].Type]; r.Identity != 0 && e.ID == r.Identity {
				// Identity is independent of the dynamic type, unlike a held value.
			} else if r.Message != 0 && e.ID == r.Message {
				if err := readsMessage(r, e, facts); err != nil {
					return err
				}
			} else if len(r.Answers) != 0 && e.ID >= r.Answers[0].Field {
				if !answers {
					return fmt.Errorf("an answer about an error is read directly")
				}
			} else if err := readsVariant(r, e, facts); err != nil {
				return err
			}
		}
		for i, a := range e.Args {
			if e.Op == "struct" && i == pointerValue && b.p.Records[e.Type].Pointer && !nonNil(known, e.Args[pointerFlag]) {
				// Nothing reads what a nil pointer points to, so this part counts only
				// if the pointer is not nil. See lowering.trusted.
				outer, before := seen, known
				seen, known = map[*Expr]bool{}, learnPointer(slices.Clip(known), e.Args[pointerFlag], true)
				err := visit(a, d+1)
				seen, known = outer, before
				if err != nil {
					return err
				}
				continue
			}
			if err := visit(a, d+1); err != nil {
				return err
			}
		}
		return nil
	}
	exprs := slices.Concat(n.Checks, []*Expr{n.Cond}, n.Values)
	for _, s := range n.ReceiverStores {
		exprs = append(exprs, s.Value)
	}
	for _, e := range exprs {
		if err := visit(e, depth); err != nil {
			return err
		}
	}
	for _, s := range n.ReceiverStores {
		if err := visit(s.Value, depth); err != nil {
			return err
		}
	}
	if n.Kind == "next" && next != nil {
		next(facts)
	}
	if n.Kind != "branch" {
		return nil
	}
	if err := b.pointerReads(n.Yes, learnPointer(facts, n.Cond, true), depth+1, next); err != nil {
		return err
	}
	return b.pointerReads(n.No, learnPointer(facts, n.Cond, false), depth+1, next)
}
