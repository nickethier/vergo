package core

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A method can change an element of a slice that its receiver holds, as in
//
//	func (b *Bits) Set(i int) { b.words[i>>6] |= 1 << (i & 63) }
//
// The struct then holds a new list. Go code that loaded the slice before the
// store still reads the same memory, so these rules keep the model right:
//
//   - indexedAccess reads and changes the list that the struct holds now, and
//     only while the struct holds the slice that the address came from.
//   - checkElementReads rejects a read through an address from another slice
//     that such a store may have changed.
//   - checkOwnedSlices rejects every later use of an older list.

// heldBy returns the address from which x was loaded if x is a slice in a
// variable or in a field of one.
func heldBy(x ssa.Value) ssa.Value {
	load, ok := x.(*ssa.UnOp)
	if !ok || load.Op != token.MUL {
		return nil
	}
	if _, ok := load.Type().Underlying().(*types.Slice); !ok {
		return nil
	}
	switch root, path := addressPath(load.X); root.(type) {
	case *ssa.Parameter, *ssa.Alloc, *ssa.Call, *ssa.Extract:
		if len(path) != 0 {
			return load.X
		}
	}
	return nil
}

// heldKey names the variable and field from which x was loaded. It is empty if
// heldBy(x) is nil.
func heldKey(x ssa.Value) string {
	addr := heldBy(x)
	if addr == nil {
		return ""
	}
	root, path := addressPath(addr)
	return fmt.Sprintf("%s %v", root.Name(), path)
}

// storedElement returns the address of the element that s changes, or nil.
func storedElement(s *ssa.Store) *ssa.IndexAddr {
	root, _ := addressPath(s.Addr)
	a, _ := root.(*ssa.IndexAddr)
	return a
}

// heldSlice is what a function does to a slice in a variable or a field.
type heldSlice struct {
	stored bool // The function changes elements of it.
	kept   bool // A receiver holds the same slice during the whole call.
}

// heldIn describes how the function uses the slice that x was loaded from.
func (l *lowering) heldIn(x ssa.Value) heldSlice {
	addr := heldBy(x)
	if addr == nil || l.p.Writable || l.p.hasMemory() {
		return heldSlice{}
	}
	key := heldKey(x)
	if h, ok := l.heldSlices[key]; ok {
		return h
	}
	var h heldSlice
	for _, b := range x.Parent().Blocks {
		for _, inst := range b.Instrs {
			if s, ok := inst.(*ssa.Store); ok {
				a := storedElement(s)
				h.stored = h.stored || a != nil && heldKey(a.X) == key
			}
		}
	}
	root, path := addressPath(addr)
	if l.p.WritableReceiver && root == l.f.Params[0] && keepsSlice(l.f, path, map[*ssa.Function]bool{}) {
		h.kept = true
		h.stored = h.stored || slices.ContainsFunc(l.receiverStores, func(to []int) bool { return overlaps(path, to) })
	}
	if l.heldSlices == nil {
		l.heldSlices = map[string]heldSlice{}
	}
	l.heldSlices[key] = h
	return h
}

// keepsSlice reports whether the receiver of f holds the same slice at path
// during the whole call. The method can still change its elements. This covers a
// slice that a loop loads once, as in for i, x := range b.words.
func keepsSlice(f *ssa.Function, path []int, seen map[*ssa.Function]bool) bool {
	if seen[f] {
		return true
	}
	seen[f] = true
	recv := f.Params[0]
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.Store:
				if root, to := addressPath(v.Addr); root == recv && overlaps(path, to) {
					return false
				}
			case *ssa.Call:
				if callee, ok := receiverCall(v, recv); ok && !keepsSlice(callee, path, seen) {
					return false
				}
			}
		}
	}
	return true
}

// sameMemory reports whether two lists describe one slice before or after
// stores to its elements.
func sameMemory(x, y *Expr) bool {
	if x == nil || y == nil {
		return false
	}
	for x.Op == "put" {
		x = x.Args[0]
	}
	for y.Op == "put" {
		y = y.Args[0]
	}
	return x == y || checkKey(x) == checkKey(y)
}
