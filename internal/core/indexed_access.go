package core

import (
	"go/token"
	"reflect"

	"golang.org/x/tools/go/ssa"
)

// Keep the historical head operation for existing storage contracts.
func storageRead(base, index *Expr) *Expr {
	if base == nil || index == nil {
		return nil
	}
	if index.Op == "const" && index.Value == "0" {
		return &Expr{Op: "head", Type: "uint64", Args: []*Expr{base}}
	}
	return indexedRead(base, index)
}

func indexedRead(base, index *Expr) *Expr {
	if base == nil || index == nil || index.Type != "int" {
		return nil
	}
	typ := base.Type
	if typ == owned || typ == localView {
		typ = borrowed
	}
	elem, ok := listElem(typ)
	if !ok {
		c, ok := collectionType(typ)
		if !ok {
			return nil
		}
		elem = c.elem
	}
	return &Expr{Op: "read", Type: elem, Args: []*Expr{base, index}}
}

// Address formation checks bounds in SSA order. A later dereference uses
// the current version of the same local array or borrowed slice. Retain
// the checked index even when a parallel assignment replaces the owner.
func (l *lowering) indexedAccess(env bindings, inst ssa.Instruction, stores *[]ReceiverStore) (*Expr, bool, error) {
	var address *ssa.IndexAddr
	var load *ssa.UnOp
	switch v := inst.(type) {
	case *ssa.IndexAddr:
		if g, ok := v.X.(*ssa.Global); ok {
			if l.fixedTable(g) != nil {
				return nil, true, l.fail(v, "expected an index no wider than an int, or a provably small one")
			}
			return nil, true, l.fail(v, "expected a package table of at most 256 byte or bool constants that only its declaration sets")
		}
		base := l.value(env, v.X)
		if _, field := v.X.(*ssa.FieldAddr); field {
			base = l.localLoad(env, v.X) // An array inside a local copy or the receiver.
		}
		if l.p.Writable {
			if !l.firstSlice(v.X) {
				return nil, true, l.fail(v, "expected the borrowed slice")
			}
			base = env[nil]
		}
		check := indexedRead(base, l.value(env, v.Index))
		if check == nil || !localAccesses(v, isList(check.Args[0].Type)) {
			return nil, true, l.fail(v, "expected a direct collection access with int index")
		}
		env[v] = check
		return check, true, nil
	case *ssa.UnOp:
		if v.Op != token.MUL {
			return nil, false, nil
		}
		address, _ = v.X.(*ssa.IndexAddr)
		load = v
	case *ssa.Store:
		address, _ = v.Addr.(*ssa.IndexAddr)
	default:
		return nil, false, nil
	}
	if address == nil {
		if l.p.Writable {
			return nil, true, l.fail(inst, "unsupported slice address or mutation")
		}
		return nil, false, nil
	}
	checked := env[address]
	if checked == nil {
		return nil, true, l.fail(inst, "missing collection address check")
	}
	// Immutable slices retain the checked value. Only an exclusive slice
	// (the nil binding) or a nonescaping stack array can change versions.
	var owner ssa.Value
	if !l.p.Writable {
		if !isArray(checked.Args[0].Type) {
			if load == nil {
				return nil, true, l.fail(inst, "store to read-only slice")
			}
			env[load] = checked
			return nil, true, nil
		}
		switch address.X.(type) {
		case *ssa.Alloc, *ssa.FieldAddr:
		default:
			return nil, true, l.fail(inst, "expected a nonescaping local array")
		}
		owner = address.X
	}
	current := env[owner]
	_, field := owner.(*ssa.FieldAddr)
	if field {
		current = l.localLoad(env, owner)
	}
	index := checked.Args[1]
	if load != nil {
		if current == checked.Args[0] || field && reflect.DeepEqual(current, checked.Args[0]) {
			env[load] = checked
			return nil, true, nil
		}
		env[load] = indexedRead(current, index)
		return env[load], true, nil
	}
	value := l.value(env, inst.(*ssa.Store).Val)
	if value == nil || value.Type != checked.Type {
		return nil, true, l.fail(inst, "invalid collection store value")
	}
	update := &Expr{Op: "store", Type: current.Type, Args: []*Expr{current, index, value}}
	if field {
		// The store replaces the whole array, which is one field of its owner.
		if err := l.storeField(env, inst, owner, update, stores); err != nil {
			return nil, true, err
		}
	} else {
		env[owner] = update
	}
	return update, true, nil
}
