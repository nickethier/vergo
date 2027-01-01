package core

import (
	"go/token"
	"reflect"
	"strconv"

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

// intIndex converts an index of any integer type to int without changing which
// indexes are in bounds. Go checks an index in its own type. No collection is
// longer than the largest int, so a value that wraps to a negative int is out
// of bounds either way. A type wider than int could wrap back into range, so
// its value first moves to the nearest of -1 and the largest int.
func intIndex(index *Expr, bits int) *Expr {
	return narrowed(index, bits, 1<<(bits-1)-1)
}

// intBound converts a slice bound or a size. The largest int can be a valid
// bound, so a larger value of a wider type moves to the number after it, which
// wraps to the smallest int.
func intBound(bound *Expr, bits int) *Expr {
	return narrowed(bound, bits, 1<<(bits-1))
}

func narrowed(x *Expr, bits int, most uint64) *Expr {
	if x == nil || x.Type == "int" {
		return x
	}
	d := goInteger(x.Type, bits)
	if d.width == 0 {
		return nil
	}
	if d.width > bits {
		limit := func(op, n string) {
			x = &Expr{Op: op, Type: x.Type, Args: []*Expr{x, {Op: "const", Type: x.Type, Value: n}}}
		}
		if d.signed {
			limit("max", "-1")
		}
		limit("min", strconv.FormatUint(most, 10))
	}
	return &Expr{Op: "convert", Type: "int", Args: []*Expr{x}}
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

// fieldArray returns the current value of an array in a struct, or nil when the
// struct is an element that a store may have changed.
func (l *lowering) fieldArray(env bindings, addr ssa.Value) *Expr {
	root, _ := addressPath(addr)
	if a, ok := root.(*ssa.IndexAddr); ok && (env[a] == nil || l.heldIn(a.X).stored || storesElement(a.X) && env[a.X] != env[a].Args[0]) {
		return nil
	}
	return l.localLoad(env, addr)
}

// readsList reports whether e reads an element of a slice. After a loop, a kept
// element is a register instead, which has no arguments.
func readsList(e *Expr) bool { return len(e.Args) != 0 && isList(e.Args[0].Type) }

// elementField splits an address into an element and the path to a field of it.
// The path is empty for the element itself. Only a slice that the function
// writes needs this for a field, because its element can change after Go takes
// the address.
func (l *lowering) elementField(env bindings, addr ssa.Value) (*ssa.IndexAddr, []int) {
	root, path := addressPath(addr)
	a, ok := root.(*ssa.IndexAddr)
	if !ok || len(path) != 0 && (l.p.Writable || env[a] == nil || !readsList(env[a]) || !storesElement(a.X) && !l.heldIn(a.X).stored) {
		return nil, nil
	}
	return a, path
}

// Address formation checks bounds in SSA order. A later dereference uses
// the current version of the same local array or borrowed slice. Retain
// the checked index even when a parallel assignment replaces the owner.
func (l *lowering) indexedAccess(env bindings, inst ssa.Instruction, stores *[]ReceiverStore) ([]*Expr, bool, error) {
	var address *ssa.IndexAddr
	var load *ssa.UnOp
	var path []int // The field of the element.
	switch v := inst.(type) {
	case *ssa.IndexAddr:
		if _, ok := v.X.(*ssa.Global); ok {
			return nil, true, l.fail(v, "expected a package variable with at most 1024 elements")
		}
		base := l.value(env, v.X)
		if _, field := v.X.(*ssa.FieldAddr); field {
			base = l.fieldArray(env, v.X) // An array inside a local copy or the receiver.
		}
		if l.p.Writable {
			if !l.firstSlice(v.X) {
				return nil, true, l.fail(v, "expected the borrowed slice")
			}
			base = env[nil]
		}
		held := l.heldIn(v.X).stored
		if held {
			// Other names for the same memory see the stores so far.
			if now := l.localLoad(env, heldBy(v.X)); sameMemory(now, base) || now != nil && l.stillHeld(v.X) {
				base = now
			}
		}
		check := indexedRead(base, intIndex(l.value(env, v.Index), l.p.Bits))
		written := storesElement(v.X)
		if check == nil || !localAccesses(v, isList(check.Args[0].Type)) {
			if check == nil || written || !l.keepElement(v, check.Args[0].Type) {
				return nil, true, l.fail(v, "expected a direct collection access").because(errAddress)
			}
		}
		if written && !held && !l.p.Writable && isSequence(check.Args[0].Type) {
			if !l.makes(v.X) {
				return nil, true, l.fail(v, "store to read-only slice").because(errStore)
			}
			if !l.exclusive(v.X) {
				return nil, true, l.fail(v, "store to a slice that something else may read").because(errStore)
			}
		}
		env[v] = check
		return []*Expr{check}, true, nil
	case *ssa.UnOp:
		if v.Op != token.MUL {
			return nil, false, nil
		}
		address, path = l.elementField(env, v.X)
		load = v
	case *ssa.Store:
		address, path = l.elementField(env, v.Addr)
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
	held := l.heldIn(address.X).stored
	if held {
		owner = heldBy(address.X)
	} else if !l.p.Writable {
		if isArray(checked.Args[0].Type) {
			switch address.X.(type) {
			case *ssa.Alloc, *ssa.FieldAddr:
			default:
				return nil, true, l.fail(inst, "expected a nonescaping local array")
			}
		} else if !storesElement(address.X) {
			env[load] = checked
			return nil, true, nil
		}
		owner = address.X
	}
	current := env[owner]
	_, field := owner.(*ssa.FieldAddr)
	if held {
		current = l.localLoad(env, owner)
		if current == nil || !sameMemory(current, checked.Args[0]) && !l.heldIn(address.X).kept && !l.stillHeld(address.X) {
			return nil, true, l.fail(inst, "use of an element after its slice was replaced")
		}
	} else if field {
		current = l.fieldArray(env, owner)
	}
	index := checked.Args[1]
	if len(path) != 0 {
		// The current element, which has the same index.
		var checks []*Expr
		element := checked
		if last := current; last.Op == "put" && checkKey(last.Args[1]) == checkKey(index) {
			// The last store wrote it. Without this, the model of n such stores
			// has a copy of the slice for each field of each of them.
			element = last.Args[2]
		} else if current != checked.Args[0] {
			element = indexedRead(current, index)
			checks = append(checks, element)
		}
		path, ok := l.modelPath(checked.Type, path)
		if !ok {
			return nil, true, l.fail(inst, "access to a field that is not modeled").because(errUnmodeled)
		}
		if load != nil {
			for _, i := range path {
				element = l.field(element, i)
			}
			env[load] = element
			return checks, true, nil
		}
		value := l.value(env, inst.(*ssa.Store).Val)
		if value != nil {
			// The store replaces the element by a copy with another field.
			value = l.updateRecord(element, path, value)
		}
		if value == nil {
			return nil, true, l.fail(inst, "invalid collection store value")
		}
		update := &Expr{Op: "put", Type: current.Type, Args: []*Expr{current, index, value}}
		if held {
			if err := l.storeField(env, inst, owner, update, stores); err != nil {
				return nil, true, err
			}
		} else {
			env[owner] = update
		}
		return append(checks, update), true, nil
	}
	if load != nil {
		if current == checked.Args[0] || (field || held) && reflect.DeepEqual(current, checked.Args[0]) {
			env[load] = checked
			return nil, true, nil
		}
		env[load] = indexedRead(current, index)
		if env[load] == nil {
			return nil, true, l.fail(inst, "missing collection value")
		}
		return []*Expr{env[load]}, true, nil
	}
	value := l.value(env, inst.(*ssa.Store).Val)
	if value == nil || value.Type != checked.Type {
		return nil, true, l.fail(inst, "invalid collection store value")
	}
	update := &Expr{Op: "store", Type: current.Type, Args: []*Expr{current, index, value}}
	if !l.p.Writable && isSequence(current.Type) {
		update.Op = "put"
	}
	if field || held {
		// The store replaces the whole array or slice, which is one field of its owner.
		if err := l.storeField(env, inst, owner, update, stores); err != nil {
			return nil, true, err
		}
	} else {
		env[owner] = update
	}
	return []*Expr{update}, true, nil
}
