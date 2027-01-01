package core

import (
	"errors"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

const writesOtherMap = "expected a local or nil map"

var (
	errLoopMap   = errors.New("unsupported map payload in a loop")
	errLocalMap  = errors.New("unsupported type of local map")
	errMapTarget = errors.New("map write outside local storage")
)

func mapAtom(t string) bool { return t == "string" || scalarType(t) }

// A loop needs a finite representation even after arbitrarily many inserts.
// Track exactly the value at a fixed parameter key. All other reads must
// feed only an increment at the same key, so dropping those writes cannot
// affect an observation, control flow or panic.
func (l *lowering) prepareLocalMaps() error {
	for _, b := range l.f.Blocks {
		for _, i := range b.Instrs {
			if m, ok := i.(*ssa.MakeMap); ok {
				if err := l.projectMap(m); err != nil {
					if l.p.Writable || !isMap(l.argument(m.Type())) {
						return err
					}
					l.keepsMap = true
				}
			}
		}
	}
	return nil
}

func (l *lowering) projectMap(m *ssa.MakeMap) error {
	t := l.typ(m.Type().Underlying().(*types.Map).Elem())
	if !number(t) || t == "int" || l.p.Writable {
		return l.fail(m, "unsupported loop map payload").because(errLoopMap)
	}
	var key ssa.Value
	for _, i := range *m.Referrers() {
		switch v := i.(type) {
		case *ssa.Lookup:
			if v.CommaOk {
				return l.fail(v, "unsupported loop presence query")
			}
			if isLocalIncrement(m, v) {
				continue
			}
			if _, ok := v.Index.(*ssa.Parameter); !ok || key != nil && key != v.Index {
				return l.fail(v, "expected one stable loop lookup key")
			}
			key = v.Index
		case *ssa.MapUpdate:
		default:
			return l.fail(i, "unsupported loop map use")
		}
	}
	if key == nil {
		return l.fail(m, "missing loop lookup key")
	}
	if l.projection == nil {
		l.projection = map[*ssa.MakeMap]ssa.Value{}
	}
	l.projection[m] = key
	return nil
}

func isLocalIncrement(m *ssa.MakeMap, r *ssa.Lookup) bool {
	if len(*r.Referrers()) != 1 {
		return false
	}
	add, ok := (*r.Referrers())[0].(*ssa.BinOp)
	if !ok || add.Op != token.ADD || add.X != r || len(*add.Referrers()) != 1 {
		return false
	}
	if _, ok := add.Y.(*ssa.Const); !ok {
		return false
	}
	w, ok := (*add.Referrers())[0].(*ssa.MapUpdate)
	if !ok || w.Map != m || w.Key != r.Index || w.Value != add {
		return false
	}
	// Do not let an intervening store or loop transition change the key.
	for j, i := range r.Block().Instrs {
		if i == r {
			return j+2 < len(r.Block().Instrs) && r.Block().Instrs[j+1] == add && r.Block().Instrs[j+2] == w
		}
	}
	return false
}

// Only a fresh allocation and a typed nil have known nilness.
func (l *lowering) localMapTest(env bindings, v *ssa.BinOp) bool {
	if v.Op != token.EQL && v.Op != token.NEQ {
		return false
	}
	if _, ok := v.X.Type().Underlying().(*types.Map); !ok {
		return false
	}
	made := false
	for _, x := range []ssa.Value{v.X, v.Y} {
		switch value := x.(type) {
		case *ssa.MakeMap:
			if l.cloned(value) != nil {
				return false
			}
			made = true
		case *ssa.Const:
			if !value.IsNil() {
				return false
			}
		default:
			return false
		}
	}
	env[v] = boolLiteral(made == (v.Op == token.NEQ))
	return true
}

// mapKey leaves out types whose values can differ from themselves.
func mapKey(t string) bool { return t == "string" || t == "bool" || number(t) }

// newMap is the contents of a map that the function made, for a call that only
// reads it. The history of its updates, newest first, is its list of entries.
func (l *lowering) newMap(env bindings, v ssa.Value) *Expr {
	m, ok := v.(*ssa.MakeMap)
	h, made := env[v]
	typ := l.argument(v.Type())
	if !ok || !made || !isMap(typ) || l.projection[m] != nil {
		return nil
	}
	if h == nil {
		return &Expr{Op: "const", Type: typ, Value: "[]"}
	}
	if h.Op != "map-history" {
		return h // See builtMap.
	}
	var entries []*Expr
	for ; h != nil; h = h.Args[2] {
		if h.Args[1] == nil {
			return nil // The history has a deletion.
		}
		entries = append(entries, h)
	}
	e := &Expr{Op: "const", Type: typ, Value: "[]"}
	for _, h := range slices.Backward(entries) {
		e = &Expr{Op: "map-entry", Type: typ, Args: []*Expr{h.Args[0], h.Args[1], e}}
	}
	return e
}

// lastEntry returns what a map has at key if the path has just written or deleted
// that key, or nil. A path often knows the type in an interface that it has stored,
// and whether a slice in it is nil. Other models keep the lookup. Those of functions
// can have proofs, and an append to a slice in a map must show where it comes from.
func (l *lowering) lastEntry(m, key *Expr) (value, has *Expr) {
	_, elem, _ := mapType(m.Type)
	if !l.rule && l.nils == nil || !l.p.Records[elem].Variant && l.p.elementSlices(elem) {
		return nil, nil
	}
	same := checkKey(key)
	for {
		switch {
		case m.Op == "map-entry" && checkKey(m.Args[0]) == same:
			return m.Args[1], boolLiteral(true)
		case m.Op == "map-delete" && checkKey(m.Args[1]) == same:
			return l.zeroField(elem, map[string]*Expr{}), boolLiteral(false)
		case m.Op == "map-entry" && differ(m.Args[0], key):
			m = m.Args[2]
		case m.Op == "map-delete" && differ(m.Args[1], key):
			m = m.Args[0]
		default:
			return nil, nil
		}
	}
}

// differ reports whether two keys are different constants.
func differ(a, b *Expr) bool {
	return a.Op == "const" && b.Op == "const" && a.Type == b.Type && a.Value != b.Value
}

// mapInput lowers a lookup in a map that is an input.
func (l *lowering) mapInput(env bindings, v *ssa.Lookup) bool {
	if _, local := v.X.(*ssa.Const); local {
		return false
	}
	m, key := l.value(env, v.X), l.value(env, v.Index)
	if m == nil || key == nil {
		return false
	}
	_, elem, ok := mapType(m.Type)
	if !ok {
		return false
	}
	value, has := l.lastEntry(m, key)
	if value == nil {
		value, has = &Expr{Op: "map-get", Type: elem, Args: []*Expr{m, key}}, &Expr{Op: "map-has", Type: "bool", Args: []*Expr{m, key}}
	}
	if !v.CommaOk {
		env[v] = value
		return true
	}
	for _, use := range *v.Referrers() {
		if x, ok := use.(*ssa.Extract); ok && x.Index == 1 {
			env[x] = has
		} else if ok {
			env[x] = value
		}
	}
	return true
}

// Acyclic maps use immutable reverse histories in the private SSA environment.
// A nil payload is a deletion. Only ordinary comparisons and values reach IR.
// Resume after the access, retaining checks exactly once before any split.
func (l *lowering) localMap(b *ssa.BasicBlock, j int, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	i := b.Instrs[j]
	if m, ok := i.(*ssa.MakeMap); ok {
		if err := l.checkLiteral(m); err != nil {
			return nil, err
		}
	}
	if handled, err := l.buildMap(env, i); err != nil {
		return nil, err
	} else if handled {
		return l.walkTail(b, j+1, env, checks, stores)
	}
	if l.p.WritableReceiver || l.p.Writable || l.p.hasMemory() || !l.work.charge(len(b.Instrs)-j, maxMapWork) {
		return nil, l.fail(i, "unsupported local map context or excessive expansion").because(errLimit)
	}
	// A branch takes the checks and the stores that came before it.
	resume := func(path bindings, c []*Expr, s []ReceiverStore) (*Node, error) {
		return l.walkTail(b, j+1, path, c, s)
	}
	read := l.operands(env)
	var root, index ssa.Value
	var payload *Expr
	switch v := i.(type) {
	case *ssa.MakeMap:
		root = v
	case *ssa.Lookup:
		root, index = v.X, v.Index
	case *ssa.MapUpdate:
		root, index, payload = v.Map, v.Key, read(v.Value)
		if payload == nil {
			return nil, l.fail(i, "unresolved map value")
		}
	case *ssa.Call:
		root = v.Call.Args[0]
		if len(v.Call.Args) == 2 {
			index = v.Call.Args[1]
		}
	}
	mt, ok := root.Type().Underlying().(*types.Map)
	if !ok || !isMap(l.argument(mt)) {
		return nil, l.fail(i, "unsupported local map type").because(errLocalMap)
	}
	m, made := root.(*ssa.MakeMap)
	c, constant := root.(*ssa.Const)
	if !made && !(constant && c.IsNil()) {
		return nil, l.fail(i, writesOtherMap).because(errMapTarget)
	}
	elem := l.typ(mt.Elem())
	zero := l.zeroRecord(elem)
	if zero == nil {
		zero = l.zeroField(elem, nil)
	}
	if elem == "string" {
		zero.Value = ""
	}
	q := l.projection[m]
	if index == nil { // make or clear
		if made {
			env[m] = nil
			if q != nil {
				env[m] = zero
			}
		}
		return resume(env, checks, stores)
	}
	k := read(index)
	if k == nil {
		return nil, l.fail(i, "unresolved map key")
	}
	eq := func(x *Expr) *Expr { return &Expr{Op: "==", Type: "bool", Args: []*Expr{k, x}} }
	if r, lookup := i.(*ssa.Lookup); lookup {
		bind := func(path bindings, e *Expr, c []*Expr, s []ReceiverStore) (*Node, error) {
			present := e != nil
			if !present {
				e = zero
			}
			if r.CommaOk {
				for _, use := range *r.Referrers() {
					x, ok := use.(*ssa.Extract)
					if !ok {
						return nil, l.fail(use, "unsupported lookup tuple use")
					}
					path[x] = e
					if x.Index == 1 {
						path[x] = boolLiteral(present)
					}
				}
			} else {
				path[r] = e
			}
			return resume(path, c, s)
		}
		if q != nil {
			if env[m] == nil {
				return nil, l.fail(i, "missing loop map state")
			}
			return bind(env, env[m], checks, stores)
		}
		var search func(*Expr, []*Expr, []ReceiverStore) (*Node, error)
		search = func(h *Expr, c []*Expr, s []ReceiverStore) (*Node, error) {
			if h == nil {
				return bind(env, nil, c, s)
			}
			if !l.work.charge(1, maxMapWork) {
				return nil, l.fail(i, "map history too large")
			}
			if k == h.Args[0] {
				return bind(env, h.Args[1], c, s)
			}
			return walkBranch(&Node{Checks: c, ReceiverStores: s}, eq(h.Args[0]), env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
				if edge == 0 {
					return bind(path, h.Args[1], nil, nil)
				}
				return search(h.Args[2], nil, nil)
			})
		}
		return search(env[m], checks, stores)
	}
	if !made {
		if payload == nil {
			return resume(env, checks, stores)
		}
		n := &Node{Kind: "panic", Checks: checks, ReceiverStores: stores}
		l.p.locations.exits[n] = l.site(i)
		return n, nil
	}
	if q != nil {
		if read(q) == nil {
			return nil, l.fail(i, "missing loop map query")
		}
		return walkBranch(&Node{Checks: checks, ReceiverStores: stores}, eq(read(q)), env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
			if edge == 0 {
				path[m] = payload
			}
			return resume(path, nil, nil)
		})
	}
	env[m] = &Expr{Op: "map-history", Args: []*Expr{k, payload, env[m]}}
	return resume(env, checks, stores)
}
