package core

import (
	"golang.org/x/tools/go/ssa"
)

// A function can fill a map in a loop and return it. The model is the list of
// its entries, newest first, in which the first one with a key counts. Such a
// map is bound to its current contents, and each write binds it to a longer
// list. A loop keeps the list in a slot, like any other value.
//
// The list has no identity, so it is right only while the function has no other
// name for the map. builtMap finds every use that could give it one. No write
// may come after it, see settled. A callee can return a map that it got, which
// call checks. Nothing but the instruction that made a map can write to it.

const (
	BuiltMapsAssumptionKey = "built_maps"
	BuiltMapsAssumption    = "A map that the function returns is modeled as a list of its entries when the function returns, in which the first one with a key counts. A write adds an entry in front, so older ones with its key stay in the list. The order of the list says nothing about the order of a range loop in Go. The model does not say whether the map is one of the arguments. Nil and empty maps have the same observations. Allocation succeeds."
)

// builtMap reports whether m has this model. Maps with fixed keys that no loop
// fills have an older one.
func (l *lowering) builtMap(m *ssa.MakeMap) (bool, error) {
	if l.projection[m] != nil || l.p.Writable || l.p.hasMemory() {
		return false, nil
	}
	if l.innerMaps && (innerMapOf(m.Type()) != nil || elementOf(m)) {
		return true, nil // mapUses has checked how the code uses it.
	}
	kept := l.loops != nil || l.header != nil || l.p.WritableReceiver
	for _, ref := range *m.Referrers() {
		kept = kept || writesMap(ref) != ""
		switch v := ref.(type) {
		case *ssa.Return, *ssa.Phi, *ssa.ChangeType:
			kept = true
		case *ssa.Store:
			if !l.fieldMaps {
				continue
			}
		case *ssa.MapUpdate:
			if v.Value != m {
				continue // Otherwise m is an element of another map now.
			}
			kept = true
		case *ssa.Lookup, *ssa.Call, *ssa.BinOp, *ssa.DebugRef, *ssa.Range:
			continue
		}
		if !settled(m, ref) {
			return false, l.fail(ref, changesHeldMap).because(errMapChanged)
		}
	}
	return kept, nil
}

// buildMap lowers an instruction that makes a map or writes to one.
func (l *lowering) buildMap(env bindings, inst ssa.Instruction) (handled bool, err error) {
	var root ssa.Value
	switch v := inst.(type) {
	case *ssa.MakeMap:
		root = v
	case *ssa.MapUpdate:
		root = v.Map
	case *ssa.Call: // delete or clear
		root = v.Call.Args[0]
	default:
		return false, nil
	}
	copies := writesMap(inst) != ""
	m, ok := root.(*ssa.MakeMap)
	if !ok && copies {
		return true, l.fail(inst, otherCopy)
	} else if !ok {
		return false, nil
	}
	if ok, err := l.builtMap(m); !ok || err != nil {
		if err == nil && copies {
			err = l.fail(inst, otherCopy)
		}
		return false, err
	}
	t := l.argument(m.Type())
	if !isMap(t) {
		return true, l.fail(inst, "unsupported local map type").because(errLocalMap)
	}
	empty := &Expr{Op: "const", Type: t, Value: "[]"}
	switch v := inst.(type) {
	case *ssa.MakeMap:
		env[m] = empty
	case *ssa.MapUpdate:
		if l.cloned(m) != nil {
			return true, l.fail(v, nilClone)
		}
		key, elem := l.value(env, v.Key), l.value(env, v.Value)
		link := func(bindings) {}
		if l.innerMaps && innerMapOf(m.Type()) != nil {
			if elem, link, err = l.innerElement(env, v); err != nil {
				return true, err
			}
		}
		if env[m] == nil || key == nil || elem == nil {
			return true, l.fail(v, "unresolved map entry")
		}
		env[m] = &Expr{Op: "map-entry", Type: t, Args: []*Expr{key, elem, env[m]}}
		link(env)
	case *ssa.Call:
		if copies {
			return true, l.copyMap(env, m, v)
		}
		if len(v.Call.Args) == 1 {
			env[m] = empty
			break
		}
		key := l.value(env, v.Call.Args[1])
		if env[m] == nil || key == nil {
			return true, l.fail(v, "unresolved map key")
		}
		env[m] = &Expr{Op: "map-delete", Type: t, Args: []*Expr{env[m], key}}
	}
	return true, nil
}

// returnsMap reports whether a value of type t is a map or holds one.
func (p *Program) returnsMap(t string) bool { return isMap(t) || p.holdsMap(t) }
