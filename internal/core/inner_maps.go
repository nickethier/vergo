package core

import (
	"go/types"
	"maps"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// A map can hold maps, and code changes one of them through a name of its own:
//
//	row, ok := table[a]
//	if !ok {
//		row = map[string]int{}
//		table[a] = row
//	}
//	row[b]++
//
// The model of table has the contents of every inner map, so a write to row
// replaces the entry of table with key a. That is right only while table alone
// holds the inner map. Each one is therefore new when the code stores it, and goes
// into one map, under one key. mapUses checks the uses of the names, and that no
// name lasts from before a loop into it. Lowering then knows on each path which
// entry a name stands for. It forgets this when another write to table, or a call,
// may have replaced the entry, and refuses to use the name after that.
//
// An inner map can be nil, and a write to it panics then. So an element is the
// same struct of two parts as a map in a field.
//
// Vergo uses this model only for a function that has no other.

const (
	InnerMapsAssumptionKey = "inner_maps"
	InnerMapsAssumption    = "A map inside a map is modeled as Made and Entries too. Two entries of a map in an argument must not hold the same map, and nothing else may use such a map while the code runs."

	lostInnerMap = "map from another map, which a write or a call may have replaced since"
)

// withInnerMaps lowers f again in the model above. err says why the others failed.
func (g *graph) withInnerMaps(f *ssa.Function, err error, args ...types.Type) (*Program, error) {
	if g.innerMaps || g.heldMaps || g.fieldMaps || g.opaqueMaps || g.fieldParts || g.lends || f.Pkg == nil {
		return nil, err
	}
	if !hasReason(err, errMapType, errMapField, errMapTarget, errMapRange, errCalleeRange, errSharedMap, errLocalMap, errMapChanged, errLoopMap, errNilMap, errSharedElement) {
		return nil, err
	}
	uses := findMapUses(f, g.code(), true)
	uses.rule = g.rule
	if !uses.changesInner {
		return nil, err
	}
	if problem := uses.check(); problem != nil {
		return nil, problem
	}
	other := g.withFields()
	other.heldMaps, other.innerMaps, other.mapUses = true, true, uses
	p, second := other.checked(f, args...)
	g.refused, g.missedPart = g.refused || other.refused, g.missedPart || other.missedPart
	if second != nil {
		return nil, second
	}
	return p, nil
}

// innerMapOf returns the type of the elements of map type t if they are maps.
func innerMapOf(t types.Type) *types.Map {
	if m, ok := types.Unalias(t).Underlying().(*types.Map); ok {
		inner, _ := types.Unalias(m.Elem()).Underlying().(*types.Map)
		return inner
	}
	return nil
}

// elementOf reports whether the code stores m in another map.
func elementOf(m *ssa.MakeMap) bool {
	return slices.ContainsFunc(namesOf(m), func(v ssa.Value) bool {
		return slices.ContainsFunc(usesOf(v), func(ref ssa.Instruction) bool {
			w, ok := ref.(*ssa.MapUpdate)
			return ok && w.Value == v
		})
	})
}

// namesOf returns m and the variables that may hold it.
func namesOf(m ssa.Value) []ssa.Value {
	names := []ssa.Value{m}
	for i := 0; i < len(names); i++ {
		for _, ref := range usesOf(names[i]) {
			if phi, ok := ref.(*ssa.Phi); ok && !slices.Contains(names, ssa.Value(phi)) {
				names = append(names, phi)
			}
		}
	}
	return names
}

// addInner adds the types of inner maps that the code changes, and of the maps
// that hold them.
func (u *mapUses) addInner() {
	add := func(t types.Type) bool {
		if u.isWritten(t) {
			return false
		}
		u.written = append(u.written, types.Unalias(t).Underlying().(*types.Map))
		return true
	}
	for _, f := range u.code {
		for inst := range instructions(f) {
			if m, ok := inst.(*ssa.MakeMap); ok && elementOf(m) {
				add(m.Type())
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, f := range u.code {
			for inst := range instructions(f) {
				var outer ssa.Value
				switch v := inst.(type) {
				case *ssa.Lookup:
					outer = v.X
				case *ssa.MapUpdate:
					outer = v.Map
				case *ssa.Range:
					outer = v.X
				default:
					continue
				}
				if inner := innerMapOf(outer.Type()); inner != nil && u.isWritten(inner) {
					u.changesInner = true
					changed = add(outer.Type()) || changed
				}
			}
		}
	}
}

// isInner reports whether t is the type of written maps that other maps hold.
func (u *mapUses) isInner(t types.Type) bool {
	return u.inner && u.isWritten(t) && slices.ContainsFunc(u.written, func(w *types.Map) bool {
		inner := innerMapOf(w)
		return inner != nil && types.Identical(inner, types.Unalias(t).Underlying())
	})
}

// nested reports whether three maps are inside each other.
func (u *mapUses) nested() bool {
	return slices.ContainsFunc(u.written, func(w *types.Map) bool {
		return u.isInner(w) && innerMapOf(w) != nil
	})
}

// changes lists what may write to a map in f, also to one that f made.
func (u *mapUses) changes(f *ssa.Function) []ssa.Instruction {
	if out, ok := u.changed[f]; ok {
		return out
	}
	var out []ssa.Instruction
	for inst := range instructions(f) {
		if m := writtenMap(inst); m != nil && u.isWritten(m.Type()) || u.writesMap(inst) || writesMap(inst) != "" {
			out = append(out, inst)
		}
	}
	u.changed[f] = out
	return out
}

// innerName checks the uses of v, which can stand for a map in another map.
func (u *mapUses) innerName(v ssa.Value) bool {
	at := v.(ssa.Instruction)
	if phi, ok := v.(*ssa.Phi); ok && loopHeader(phi.Block()) {
		return false
	}
	changes := u.changes(at.Parent())
	for _, ref := range usesOf(v) {
		if !u.innerUse(v, ref, changes) {
			return false
		}
		if crossesLoop(at, ref) && slices.ContainsFunc(changes, func(w ssa.Instruction) bool { return follows(w, at, nil) }) {
			return false
		}
	}
	return true
}

// innerSource reports whether v comes out of another map, or can be a new map.
func (u *mapUses) innerSource(v ssa.Value) bool {
	if x, ok := v.(*ssa.Extract); ok {
		switch from := x.Tuple.(type) {
		case *ssa.Lookup:
			return true
		case *ssa.Next:
			return !from.IsString
		}
		return false
	}
	return true
}

func (u *mapUses) innerUse(v ssa.Value, ref ssa.Instruction, changes []ssa.Instruction) bool {
	switch x := ref.(type) {
	case *ssa.Phi:
		return !loopHeader(x.Block())
	case *ssa.Range:
		return !slices.ContainsFunc(changes, func(w ssa.Instruction) bool { return follows(w, ref, nil) })
	case *ssa.MapUpdate:
		return x.Map != v || x.Value != v
	}
	if _, made := v.(*ssa.MakeMap); made && writesMap(ref) != "" && ref.(*ssa.Call).Call.Args[0] == v {
		return ref.(*ssa.Call).Call.Args[1] != v
	}
	return u.reads(ref, v) || writtenMap(ref) == v
}

// innerMade checks the uses of a new map that goes into another map.
func (u *mapUses) innerMade(m *ssa.MakeMap) bool {
	names := namesOf(m)
	changes := u.changes(m.Parent())
	var stores, refs []ssa.Instruction
	again := false // The loop may store the same map again.
	for _, v := range names {
		for _, ref := range usesOf(v) {
			if !u.innerUse(v, ref, changes) {
				return false
			}
			if w, ok := ref.(*ssa.MapUpdate); ok && w.Value == v {
				stores = append(stores, ref)
				again = again || storesAgain(m, v, names, ref)
			}
			refs = append(refs, ref)
		}
	}
	if again {
		return false
	}
	for _, s := range stores {
		for _, ref := range refs {
			if follows(ref, s, m.Block()) && crossesLoop(s, ref) {
				return false
			}
		}
	}
	return true
}

// storesAgain reports whether store, which puts the name v of m in a map, can run
// twice for the same run of m.
func storesAgain(m *ssa.MakeMap, v ssa.Value, names []ssa.Value, store ssa.Instruction) bool {
	phi, ok := v.(*ssa.Phi)
	if !ok {
		return follows(store, store, m.Block())
	}
	for i, edge := range phi.Edges {
		pred := phi.Block().Preds[i]
		if slices.Contains(names, edge) && pred != m.Block() && (pred == store.Block() || reachesWithin(store.Block(), pred, m.Block())) {
			return true
		}
	}
	return false
}

func loopHeader(b *ssa.BasicBlock) bool { return slices.ContainsFunc(b.Preds, b.Dominates) }

// crossesLoop reports whether use can run after def, with the start of a loop in
// between that does not contain def.
func crossesLoop(def, use ssa.Instruction) bool {
	for _, h := range def.Parent().Blocks {
		if loopHeader(h) && !inLoop(h, def.Block()) && reachesBlock(def.Block(), h) && (h == use.Block() || reachesBlock(h, use.Block())) {
			return true
		}
	}
	return false
}

// inLoop reports whether b is in the loop with header h.
func inLoop(h, b *ssa.BasicBlock) bool {
	return h.Dominates(b) && (b == h || slices.ContainsFunc(h.Preds, func(p *ssa.BasicBlock) bool {
		return h.Dominates(p) && (p == b || reachesWithin(b, p, h))
	}))
}

func reachesBlock(from, to *ssa.BasicBlock) bool { return reachesWithin(from, to, nil) }

// reachesWithin reports whether a path of at least one step leads from one block
// to the other without the block without.
func reachesWithin(from, to, without *ssa.BasicBlock) bool {
	seen := map[*ssa.BasicBlock]bool{}
	pending := slices.Clone(from.Succs)
	for len(pending) != 0 {
		b := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if b == to {
			return true
		}
		if seen[b] || b == without {
			continue
		}
		seen[b] = true
		pending = append(pending, b.Succs...)
	}
	return false
}

// An innerKey binds what a name of an inner map stands for on a path. That is one
// of three expressions, which never reach the program:
//
//   - innerEntry is the entry of the map at place ID with the key Args[0]. Args[1]
//     is what that map was when this was last known, or nil if another map may be
//     there since.
//   - innerNew is a new map that no other map holds yet, place ID.
//   - innerFrozen is a map that nothing changes, or nil. Args[0] has its two parts.
type innerKey struct{ ssa.Value }

const (
	innerEntry  = "inner-entry"
	innerNew    = "inner-new"
	innerFrozen = "inner-frozen"
)

// innerPlace is a variable that holds a map: one that the function made, or a
// field of a struct.
type innerPlace struct {
	made *ssa.MakeMap
	addr *ssa.FieldAddr
	path string
}

// placeOfMap returns the place of v, or -1 if v is not a variable that the
// function can change.
func (l *lowering) placeOfMap(v ssa.Value) int {
	p := innerPlace{}
	if m, ok := v.(*ssa.MakeMap); ok {
		p.made = m
	} else if addr := fieldOfMap(v); addr != nil {
		root, path := addressPath(addr)
		p.addr = addr
		for _, i := range path {
			p.path += "." + strconv.Itoa(i)
		}
		i := slices.IndexFunc(l.innerPlaces, func(q innerPlace) bool {
			if q.addr == nil || q.path != p.path {
				return false
			}
			other, _ := addressPath(q.addr)
			return other == root
		})
		if i >= 0 {
			return i
		}
	} else {
		return -1
	}
	if p.made != nil {
		if i := slices.IndexFunc(l.innerPlaces, func(q innerPlace) bool { return q.made == p.made }); i >= 0 {
			return i
		}
	}
	l.innerPlaces = append(l.innerPlaces, p)
	return len(l.innerPlaces) - 1
}

// placeValue returns the entries of the map at a place.
func (l *lowering) placeValue(env bindings, place int) *Expr {
	p := l.innerPlaces[place]
	if p.made != nil {
		if e := env[p.made]; e != nil && isMap(e.Type) {
			return e
		}
		return nil
	}
	if held := l.localLoad(env, p.addr); held != nil && l.p.heldMap(held.Type) {
		return l.field(held, heldEntries)
	}
	return nil
}

func getEntry(m, key *Expr) *Expr {
	_, elem, _ := mapType(m.Type)
	return latest(&Expr{Op: "map-get", Type: elem, Args: []*Expr{m, key}})
}

// innerHeld returns both parts of the inner map that v names, and whether v names
// one. The first result is nil if that is not known any more.
func (l *lowering) innerHeld(env bindings, v ssa.Value) (*Expr, bool) {
	if !l.innerMaps || v == nil {
		return nil, false
	}
	at := env[innerKey{v}]
	if at == nil {
		return nil, false
	}
	switch at.Op {
	case innerFrozen:
		return at.Args[0], true
	case innerNew:
		entries := env[l.innerPlaces[at.ID].made]
		if entries == nil {
			return nil, true
		}
		return &Expr{Op: "struct", Type: heldMapKey(entries.Type), Args: []*Expr{boolLiteral(true), entries}}, true
	}
	m := l.placeValue(env, at.ID)
	if m == nil || at.Args[1] == nil || checkKey(m) != checkKey(at.Args[1]) {
		return nil, true
	}
	return getEntry(m, at.Args[0]), true
}

// bindInner says what a phi stands for on this path.
func (l *lowering) bindInner(prior, env bindings, phi *ssa.Phi, edge ssa.Value) {
	if !l.innerMaps || !isGoMap(phi.Type()) {
		return
	}
	delete(env, innerKey{phi})
	if at := prior[innerKey{edge}]; at != nil {
		env[innerKey{phi}] = at
	} else if m, ok := edge.(*ssa.MakeMap); ok && prior[m] != nil {
		env[innerKey{phi}] = &Expr{Op: innerNew, ID: l.placeOfMap(m)}
	} else if nilConstant(edge) {
		if t := l.heldMapField(phi.Type()); t != "" {
			env[innerKey{phi}] = &Expr{Op: innerFrozen, Args: []*Expr{l.zeroRecord(t)}}
		}
	}
	if env[innerKey{phi}] != nil {
		delete(env, phi)
	}
}

// loseInner forgets what the names of entries stand for before inst puts another
// map in their place, or removes all entries. The new contents can be equal to the
// old ones, so a comparison of both does not show this.
func (l *lowering) loseInner(env bindings, inst ssa.Instruction) {
	_, store := inst.(*ssa.Store)
	cleared := -1
	if m := writtenMap(inst); m != nil {
		call, ok := inst.(ssa.CallInstruction)
		if !ok || len(call.Common().Args) != 1 || innerMapOf(m.Type()) == nil {
			return // It changes one entry, or an inner map.
		}
		cleared = l.placeOfMap(m)
	} else if !l.mapUses.writesMap(inst) {
		return
	}
	for k, at := range env {
		if _, ok := k.(innerKey); ok && at.Op == innerEntry && (cleared < 0 || at.ID == cleared) && (!store || l.innerPlaces[at.ID].addr != nil) {
			env[k] = &Expr{Op: innerEntry, ID: at.ID, Args: []*Expr{at.Args[0], nil}}
		}
	}
}

// restamp replaces what the names of entries of a map know about it after a write
// that leaves the entries themselves alone.
func (l *lowering) restamp(env bindings, place int, old string, now *Expr, keep func(key *Expr) bool) {
	for k, at := range env {
		if _, ok := k.(innerKey); ok && at.Op == innerEntry && at.ID == place && at.Args[1] != nil && checkKey(at.Args[1]) == old && keep(at.Args[0]) {
			env[k] = &Expr{Op: innerEntry, ID: place, Args: []*Expr{at.Args[0], now}}
		}
	}
}

// innerElement returns the model of an inner map that inst stores in another map,
// and a function that records on a path that the map has an entry now.
func (l *lowering) innerElement(env bindings, inst *ssa.MapUpdate) (*Expr, func(path bindings), error) {
	key := l.value(env, inst.Key)
	place := l.placeOfMap(inst.Map)
	if key == nil || place < 0 {
		return nil, nil, l.fail(inst, "unresolved map entry")
	}
	before := l.placeValue(env, place)
	if before == nil {
		return nil, nil, l.fail(inst, "unresolved map entry")
	}
	old := checkKey(before)
	at := env[innerKey{inst.Value}]
	made, fresh := inst.Value.(*ssa.MakeMap)
	if at != nil && at.Op == innerNew {
		made, fresh = l.innerPlaces[at.ID].made, true
	} else if at != nil {
		fresh = false
	}
	others := func(k *Expr) bool { return k.Op == "const" && key.Op == "const" && k.Value != key.Value }
	switch {
	case fresh:
		if l.cloned(made) != nil || env[made] == nil {
			return nil, nil, l.fail(inst, "unresolved map entry")
		}
		held := &Expr{Op: "struct", Type: heldMapKey(env[made].Type), Args: []*Expr{boolLiteral(true), env[made]}}
		return held, func(path bindings) {
			now := l.placeValue(path, place)
			l.restamp(path, place, old, now, others)
			entry := &Expr{Op: innerEntry, ID: place, Args: []*Expr{key, now}}
			id := l.placeOfMap(made)
			for k, at := range path {
				if _, ok := k.(innerKey); ok && at.Op == innerNew && at.ID == id {
					path[k] = entry
				}
			}
			path[innerKey{made}] = entry
			delete(path, made)
		}, nil
	case nilConstant(inst.Value), at != nil && at.Op == innerFrozen && at.Args[0].Op == "struct" && checkKey(at.Args[0].Args[heldMade]) == checkKey(boolLiteral(false)):
		zero := l.zeroRecord(l.heldMapField(inst.Value.Type()))
		return zero, func(path bindings) { l.restamp(path, place, old, l.placeValue(path, place), others) }, nil
	case at != nil && at.Op == innerEntry && at.ID == place && checkKey(at.Args[0]) == checkKey(key):
		held, _ := l.innerHeld(env, inst.Value)
		if held == nil {
			return nil, nil, l.fail(inst, lostInnerMap)
		}
		return held, func(path bindings) {
			l.restamp(path, place, old, l.placeValue(path, place), func(k *Expr) bool { return others(k) || checkKey(k) == checkKey(key) })
		}, nil
	}
	return nil, nil, l.fail(inst, "map that a second entry or another map may hold")
}

// innerMapStep lowers the instructions that read an inner map out of another map
// or write to one.
func (l *lowering) innerMapStep(b *ssa.BasicBlock, j int, env bindings, checks []*Expr, stores *[]ReceiverStore) (n *Node, handled bool, err error) {
	inst := b.Instrs[j]
	switch v := inst.(type) {
	case *ssa.MakeMap:
		id := l.placeOfMap(v)
		for k, at := range env {
			if _, ok := k.(innerKey); ok && at.ID == id && at.Op != innerFrozen {
				delete(env, k) // They are names of the map that an earlier pass made.
			}
		}
		delete(env, innerKey{v})
		return nil, false, nil
	case *ssa.Lookup:
		if innerMapOf(v.X.Type()) == nil {
			break
		}
		m, key := l.value(env, v.X), l.value(env, v.Index)
		if m == nil || key == nil {
			return nil, true, l.fail(v, lostInnerMap)
		}
		at := &Expr{Op: innerFrozen, Args: []*Expr{getEntry(m, key)}}
		if place := l.placeOfMap(v.X); place >= 0 {
			if now := l.placeValue(env, place); now == nil || checkKey(now) != checkKey(m) {
				return nil, true, l.fail(v, lostInnerMap)
			}
			at = &Expr{Op: innerEntry, ID: place, Args: []*Expr{key, m}}
		}
		if !v.CommaOk {
			env[innerKey{v}] = at
			return nil, true, nil
		}
		for _, use := range usesOf(v) {
			if x, ok := use.(*ssa.Extract); ok && x.Index == 1 {
				env[x] = &Expr{Op: "map-has", Type: "bool", Args: []*Expr{m, key}}
			} else if ok {
				env[innerKey{x}] = at
			}
		}
		return nil, true, nil
	case *ssa.Extract:
		if _, ok := v.Tuple.(*ssa.Next); ok && isGoMap(v.Type()) && env[v] != nil && l.p.heldMap(env[v].Type) {
			env[innerKey{v}] = &Expr{Op: innerFrozen, Args: []*Expr{env[v]}}
			delete(env, v)
			return nil, true, nil
		}
		if env[innerKey{v}] != nil {
			return nil, true, nil
		}
	}
	if writesMap(inst) != "" && env[innerKey{inst.(*ssa.Call).Call.Args[0]}] != nil {
		return nil, true, l.fail(inst, "copy of entries to a map that another map holds")
	}
	m := writtenMap(inst)
	if m == nil {
		return nil, false, nil
	}
	at := env[innerKey{m}]
	if at == nil {
		return nil, false, nil
	}
	held, _ := l.innerHeld(env, m)
	if held == nil {
		return nil, true, l.fail(inst, lostInnerMap)
	}
	entries := l.field(held, heldEntries)
	t := entries.Type
	var next *Expr
	update := false
	switch v := inst.(type) {
	case *ssa.MapUpdate:
		key, elem := l.value(env, v.Key), l.value(env, v.Value)
		if key == nil || elem == nil {
			return nil, true, l.fail(v, "unresolved map entry")
		}
		next, update = &Expr{Op: "map-entry", Type: t, Args: []*Expr{key, elem, entries}}, true
	case *ssa.Call:
		next = &Expr{Op: "const", Type: t, Value: "[]"}
		if len(v.Call.Args) == 2 {
			key := l.value(env, v.Call.Args[1])
			if key == nil {
				return nil, true, l.fail(v, "unresolved map key")
			}
			next = &Expr{Op: "map-delete", Type: t, Args: []*Expr{entries, key}}
		}
	default:
		return nil, true, l.fail(inst, "unsupported write to a map in a map")
	}
	if at.Op == innerNew {
		env[l.innerPlaces[at.ID].made] = next
		return nil, true, nil
	}
	write := func(path bindings, stores *[]ReceiverStore) error {
		if at.Op == innerFrozen {
			return l.fail(inst, "write to a map that came out of another map")
		}
		outer := l.placeValue(path, at.ID)
		old := checkKey(outer)
		now := &Expr{Op: "map-entry", Type: outer.Type, Args: []*Expr{at.Args[0], {Op: "struct", Type: held.Type, Args: []*Expr{boolLiteral(true), next}}, outer}}
		if p := l.innerPlaces[at.ID]; p.made != nil {
			path[p.made] = now
		} else {
			both := l.localLoad(path, p.addr)
			val := &Expr{Op: "struct", Type: both.Type, Args: []*Expr{l.field(both, heldMade), now}}
			if err := l.storeField(path, inst, p.addr, val, stores); err != nil {
				return err
			}
		}
		l.restamp(path, at.ID, old, l.placeValue(path, at.ID), func(*Expr) bool { return true })
		return nil
	}
	made := l.field(held, heldMade)
	if made.Op == "const" {
		if made.Value == "true" {
			return nil, true, write(env, stores)
		}
		if !update {
			return nil, true, nil
		}
		n := &Node{Kind: "panic", Checks: checks, ReceiverStores: *stores}
		l.p.locations.exits[n] = l.site(inst)
		return n, true, nil
	}
	if !l.work.charge(1, maxIRSize) {
		return nil, true, l.fail(inst, "excessive path expansion").because(errLimit)
	}
	n, err = walkBranch(&Node{Checks: checks, ReceiverStores: *stores}, made, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
		var stores []ReceiverStore
		if edge == 1 {
			if update {
				n := &Node{Kind: "panic"}
				l.p.locations.exits[n] = l.site(inst)
				return n, nil
			}
		} else if err := write(path, &stores); err != nil {
			return nil, err
		}
		return l.walkTail(b, j+1, path, nil, stores)
	})
	return n, true, err
}

// hasInnerMaps reports whether a value of type t has maps in a map.
func (p *Program) hasInnerMaps(t string) bool {
	inner := func(t string) bool {
		_, elem, ok := mapType(t)
		return ok && p.heldMap(elem)
	}
	return inner(t) || p.holds(t, inner)
}
