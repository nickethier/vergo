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

// stillHeld reports whether a local struct or the receiver holds the slice x at every place that
// uses an element of x. Then x names the current list, also when a loop loads it
// once, as in for _, r := range t.rows.
func (l *lowering) stillHeld(x ssa.Value) bool {
	if known, ok := l.stillHolds[x]; ok {
		return known
	}
	if l.stillHolds == nil {
		l.stillHolds = map[ssa.Value]bool{}
	}
	l.stillHolds[x] = l.neverReplaced(x)
	return l.stillHolds[x]
}

func (l *lowering) neverReplaced(x ssa.Value) bool {
	writes, ok := l.replacements(x)
	if !ok {
		return false
	}
	load := x.(*ssa.UnOp)
	var uses []ssa.Instruction
	for _, ref := range *x.Referrers() {
		if a, ok := ref.(*ssa.IndexAddr); ok {
			uses = append(append(uses, a), addressReads(a, nil)...)
		}
	}
	for _, w := range writes {
		if runsAfter(w, load, load) && slices.ContainsFunc(uses, func(use ssa.Instruction) bool { return runsAfter(use, w, load) }) {
			return false
		}
	}
	return true
}

// followed returns the load of the slice x if a loop can use the slice that a
// local struct holds in place of x. The two would share their memory, and then
// nothing could append to it. No other loop needs this.
func (l *lowering) followed(x ssa.Value) *ssa.UnOp {
	if heldBy(x) == nil {
		return nil
	}
	load, known := l.loads[x]
	if !known {
		if l.loads == nil {
			l.loads = map[ssa.Value]*ssa.UnOp{}
		}
		load = l.findFollowed(x)
		l.loads[x] = load
	}
	return load
}

func (l *lowering) findFollowed(x ssa.Value) *ssa.UnOp {
	if l.p.Writable || l.p.hasMemory() {
		return nil
	}
	load := x.(*ssa.UnOp)
	if root, _ := addressPath(load.X); l.structs[root] == 0 && !l.mayKeepStruct(root) || !l.stillHeld(x) {
		return nil
	}
	writes, _ := l.replacements(x)
	if !slices.ContainsFunc(writes, func(w ssa.Instruction) bool { return canRepeat(w.Block()) }) {
		return nil
	}
	// Any other use of x, also as the operand of a later pass.
	for _, ref := range *x.Referrers() {
		switch ref.(type) {
		case *ssa.IndexAddr, *ssa.DebugRef:
		default:
			if slices.ContainsFunc(writes, func(w ssa.Instruction) bool { return runsAfter(w, load, load) && runsAfter(ref, w, load) }) {
				return nil
			}
		}
	}
	return load
}

// followedElement reports whether a is the address of an element of a slice that
// a struct still holds wherever a is used, as in
//
//	x := &s.sessions[i]
//	for _, have := range x.scopes { ... }
//
// The loop then needs only the struct and the index.
func (l *lowering) followedElement(a *ssa.IndexAddr) bool {
	if heldBy(a.X) == nil || l.p.Writable || l.p.hasMemory() || l.pointers || !l.p.genericLoop() || !l.stillHeld(a.X) {
		return false
	}
	root, _ := addressPath(heldBy(a.X))
	return l.p.WritableReceiver && root == l.f.Params[0] || l.structs[root] != 0 || l.mayKeepStruct(root)
}

// bindElements gives a pass the elements that live has. The read is a check
// again, although the index cannot be out of range by now.
func (l *lowering) bindElements(env bindings, live []*ssa.IndexAddr) (checks []*Expr, err error) {
	for _, a := range live {
		read := indexedRead(l.localLoad(env, heldBy(a.X)), intIndex(l.value(env, a.Index), l.p.Bits))
		if read == nil {
			return nil, l.fail(a, "unsupported live value at loop header").because(errLoopValue)
		}
		env[a] = read
		checks = append(checks, read)
	}
	return checks, nil
}

func canRepeat(b *ssa.BasicBlock) bool {
	seen := map[*ssa.BasicBlock]bool{}
	pending := slices.Clone(b.Succs)
	for len(pending) != 0 {
		next := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if next == b {
			return true
		}
		if !seen[next] {
			seen[next] = true
			pending = append(pending, next.Succs...)
		}
	}
	return false
}

// bindFollowed gives a pass the slices that liveAfterPhis left out.
func (l *lowering) bindFollowed(env bindings) {
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			if x, ok := inst.(*ssa.UnOp); ok && l.followed(x) != nil {
				if now := l.localLoad(env, x.X); now != nil {
					env[x] = now
				}
			}
		}
	}
}

// replacements lists the instructions that can store another slice where x was
// loaded from. It returns false if x does not come from a local struct or the
// receiver, or if the address of the struct has other uses.
func (l *lowering) replacements(x ssa.Value) ([]ssa.Instruction, bool) {
	if heldBy(x) == nil {
		return nil, false
	}
	root, path := addressPath(x.(*ssa.UnOp).X)
	_, local := root.(*ssa.Alloc)
	if receiver := l.p.WritableReceiver && root == l.f.Params[0]; !local && !receiver || wrapped(root) != nil {
		return nil, false
	}
	var writes []ssa.Instruction
	ok := replaces(root, nil, path, &writes)
	return writes, ok
}

// replaces adds the instructions that can store another slice at path in the
// variable whose part at the path from has the address addr. It returns false if
// it does not know what happens to an address.
func replaces(addr ssa.Value, from, path []int, writes *[]ssa.Instruction) bool {
	if !overlaps(from, path) {
		return true
	}
	for _, ref := range *addr.Referrers() {
		switch v := ref.(type) {
		case *ssa.DebugRef:
		case *ssa.UnOp:
			if v.Op != token.MUL {
				return false
			}
		case *ssa.Store:
			if v.Addr != addr {
				return false
			}
			*writes = append(*writes, v)
		case *ssa.FieldAddr:
			if !replaces(v, append(slices.Clip(from), v.Field), path, writes) {
				return false
			}
		case *ssa.Call:
			*writes = append(*writes, v)
		default:
			return false
		}
	}
	return true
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
