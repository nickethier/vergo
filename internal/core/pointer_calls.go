package core

import (
	"fmt"
	"go/types"
	"reflect"

	"golang.org/x/tools/go/ssa"
)

// A function with pointer inputs can call the pointer methods of the struct
// they point to. Each identity partition already says which pointers are nil
// and which share a struct, so a call passes the contents of one known struct
// and a writing method gives back its next contents.

// pointerCalls reports whether p calls pointer methods on what its pointer
// inputs point to. Its nodes then log every store and call, for Validate.
func (p *Program) pointerCalls() bool { return p.capabilities().has(recordSnapshots | branchStores) }

// pointerMethod returns the pointer method that c calls on a struct of the type
// that ptr points to.
func pointerMethod(c *ssa.Call, ptr types.Type) *ssa.Function {
	if len(c.Call.Args) == 0 || !types.Identical(c.Call.Args[0].Type(), ptr) {
		return nil
	}
	f := structCall(c, c.Call.Args[0])
	if f == nil || f.Signature.Recv() == nil {
		return nil // Functions that get a pointer have a model of their own.
	}
	return f
}

// findPointerCalls selects the format with a log if f calls such a method. It
// runs before the boundary is laid out, which depends on the format, and returns
// the first such call.
func (l *lowering) findPointerCalls(ptr types.Type) (*ssa.Call, error) {
	var calls []*ssa.Call
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			if c, ok := inst.(*ssa.Call); ok && pointerMethod(c, ptr) != nil {
				calls = append(calls, c)
			}
		}
	}
	if len(calls) == 0 {
		return nil, nil
	}
	l.p.Version = wireVersion(recordSnapshots | branchStores)
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			if c, ok := inst.(*ssa.Call); ok && writerTarget(c) != nil {
				return nil, l.fail(c, "function that changes a pointer's struct called next to a pointer method")
			}
		}
	}
	return calls[0], l.checkPointerOrder(calls)
}

// checkPointerOrder rejects a read in the same statement as a call that may
// change what it reads. Two pointers can hold the same address, and a read
// through a nil pointer stops the call only if it comes first.
func (l *lowering) checkPointerOrder(calls []*ssa.Call) error {
	ptr := calls[0].Call.Args[0].Type()
	roots := map[ssa.Value]bool{}
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			var addr ssa.Value
			switch v := inst.(type) {
			case *ssa.UnOp:
				addr = v.X
			case *ssa.FieldAddr:
				addr = v
			default:
				continue
			}
			root, _ := addressPath(addr)
			if !types.Identical(root.Type(), ptr) || roots[root] {
				continue
			}
			roots[root] = true
			if c := unorderedWrite(l.f, root, func(c *ssa.Call) [][]int {
				f := pointerMethod(c, ptr)
				if f == nil || separate(root, c.Call.Args[0]) {
					return nil
				}
				writes := receiverWrites(f, map[*ssa.Function]bool{})
				if len(writes) != 0 && root != c.Call.Args[0] {
					return [][]int{nil}
				}
				return writes
			}); c != nil {
				return l.fail(c, unorderedRead).because(errHandover)
			}
		}
	}
	return nil
}

// separate reports whether two pointers can never hold the same address: a new
// struct differs from the inputs and from any other new one.
func separate(a, b ssa.Value) bool {
	_, x := a.(*ssa.Alloc)
	_, y := b.(*ssa.Alloc)
	_, p := a.(*ssa.Parameter)
	_, q := b.(*ssa.Parameter)
	return a != b && (x && (y || q) || y && p)
}

// pointerCall lowers a call of a pointer method on a struct in the store.
func (l *lowering) pointerCall(env bindings, c *ssa.Call, f *ssa.Function, stores *[]ReceiverStore) (*Expr, error) {
	ref := l.reference(env, c.Call.Args[0])
	if ref == nil {
		return nil, l.fail(c, "unresolved receiver of a pointer method")
	}
	if ref.ID == absent {
		return nil, l.fail(c, "pointer method called where its receiver can be nil")
	}
	state := liveCell(l.store.cells[ref.ID], l.store.elem).load(env)
	if state == nil {
		return nil, l.fail(c, "unbound receiver of a pointer method")
	}
	e := &Expr{Type: l.typ(c.Type()), Args: []*Expr{state}}
	for _, a := range c.Call.Args[1:] {
		x := l.value(env, a)
		if x == nil {
			return nil, l.fail(c, "unsupported argument of a pointer method")
		}
		e.Args = append(e.Args, x)
	}
	id, err := l.bindCallee(l.target(f), false, false, nil, nil)
	if err != nil {
		return nil, fmt.Errorf("%w: %w", l.fail(c, "unsupported callee"), err)
	}
	l.finishCall(e, id)
	q := l.p.callee(id)
	if len(q.MapVisits) != 0 {
		return nil, l.fail(c, rangeInCallee).because(errCalleeRange)
	}
	if summarizeEffects(q).MayPanic {
		l.p.FailureState = true
	}
	if q.Step != nil || !l.p.allowsHelper(q) {
		return nil, l.fail(c, "method that can panic, loops or returns a slice or array called through a pointer input").because(errBorrow)
	}
	l.beforeCheck[e] = l.projectRoots(env)
	next := state
	if q.WritableReceiver {
		last := len(q.Results) - 1
		if last == 0 {
			e.Type = q.Results[0]
		}
		next = callResult(e, q.Results[last], last)
		if !l.writeSnapshot(env, ref.ID, next) {
			return nil, l.fail(c, "invalid result of a pointer method")
		}
		if last == 1 {
			env[c] = callResult(e, q.Results[0], 0)
		}
	}
	*stores = append(*stores, ReceiverStore{Local: ref.ID + 1, Value: next, Call: true})
	l.renderSite(e, c.Pos())
	l.p.locations.checks[e] = l.site(c)
	return e, nil
}

// logSnapshot records a direct store to a struct in the store.
func (l *lowering) logSnapshot(stores *[]ReceiverStore, cell int, path []int, value *Expr) {
	if l.p.pointerCalls() {
		*stores = append(*stores, ReceiverStore{Local: cell + 1, Path: path, Value: value})
	}
}

// unreachable stands for the contents behind a pointer that is nil or equal to
// an earlier one. No store or call may name it.
var unreachable = &Expr{Op: "unreachable"}

// validatePointerCalls replays the log in every partition. Each method must get
// the contents that earlier stores and calls left in its struct, and the final
// snapshots must include everything that was written.
func (b *bodyValidator) validatePointerCalls() error {
	p := b.p
	width := p.MemoryWidth()
	var err error
	valid := p.eachPartition(p.Entry, func(n *Node, part []int) bool {
		states := make([]*Expr, width)
		for i, cell := range part {
			states[i] = unreachable
			if cell == i {
				states[i] = &Expr{Op: "arg", Type: p.Inputs[width+i], ID: width + i}
			}
		}
		found := false
		err = b.replayStructs(n, states, &found, 0, func(n *Node, states []*Expr) error {
			if len(n.Values) < width {
				return nil // A panic with nothing written has no final snapshots.
			}
			final := n.Values[len(n.Values)-width:]
			for i, cell := range part {
				if cell == i && !reflect.DeepEqual(final[i], states[i]) {
					return fmt.Errorf("final snapshot %d loses a store or call", i)
				}
			}
			return nil
		})
		return err == nil
	})
	if err == nil && !valid {
		err = fmt.Errorf("invalid memory partition")
	}
	return err
}
