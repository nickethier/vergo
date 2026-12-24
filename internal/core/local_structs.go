package core

import (
	"fmt"
	"go/token"
	"reflect"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A function can call pointer methods on a struct in one of its own variables.
// The struct is a value here: a call passes the current contents and a writing
// method gives back the next ones. That is correct while the variable is the
// only way to reach the memory, so every use of its address is checked.

const unorderedRead = "Go does not order a field read against a call that changes the field in the same statement"

// localStructs reports whether p calls pointer methods on its own variables.
// Its nodes then log every store and call on them, for Validate to replay.
func (p *Program) localStructs() bool { return p.capabilities() == branchStores }

// findLocalStructs numbers the variables that hold such a struct from 1. It also
// numbers the new structs that l.f returns or gets from a call.
func (l *lowering) findLocalStructs() error {
	if l.p.WritableReceiver || l.p.ReadOnlyReceiver {
		return nil // A method can call pointer methods only on its receiver.
	}
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			a, ok := inst.(ssa.Value)
			if !ok {
				continue
			}
			switch v := inst.(type) {
			case *ssa.Alloc:
				if !callsOwnMethod(v) && (len(l.p.NewResults) == 0 || !returned(v)) {
					continue
				}
			case *ssa.Call, *ssa.Extract:
				if !newStruct(a) || l.typ(structPointer(a.Type())) == "" {
					continue // Binding the callee reports why.
				}
				if onlyError(a) {
					continue // Its contents do not matter.
				}
			default:
				continue
			}
			if l.header != nil || l.loops != nil {
				return l.fail(inst, "pointer to a local struct used in a function with a loop")
			}
			if l.p.Writable || l.p.hasMemory() || l.callback != nil || l.borrow != nil {
				return l.fail(inst, "pointer to a local struct used in an unsupported context")
			}
			if err := l.checkLocalStruct(a); err != nil {
				return err
			}
			if l.structs == nil {
				l.structs = map[ssa.Value]int{}
			}
			l.structs[a] = len(l.structs) + 1
		}
	}
	if l.structs != nil {
		l.p.Version = wireVersion(branchStores)
	}
	return nil
}

// structCall returns the pointer method that ref calls on the struct at a.
func structCall(ref ssa.Instruction, a ssa.Value) *ssa.Function {
	c, ok := ref.(*ssa.Call)
	if !ok {
		return nil
	}
	f, ok := receiverCall(c, a)
	if !ok {
		return nil
	}
	if _, err := methodReceiver(f.Signature); err != nil {
		return nil
	}
	return f
}

// checkLocalStruct accepts loads, stores, field accesses and calls of the
// struct's own methods. The rules for a receiver then hold inside each method,
// so none can keep the address after it returns. The function itself can return
// the address once.
func (l *lowering) checkLocalStruct(a ssa.Value) error {
	for _, ref := range *a.Referrers() {
		switch v := ref.(type) {
		case *ssa.Store:
			if v.Addr != a {
				return l.fail(v, "address of a local struct is stored")
			}
		case *ssa.UnOp:
			if v.Op != token.MUL {
				return l.fail(v, "unsupported use of the address of a local struct")
			}
		case *ssa.FieldAddr:
			if !localAccesses(v, true) {
				return l.fail(v, "unsupported use of the address of a field in a local struct")
			}
		case *ssa.Call:
			if structCall(v, a) == nil {
				return l.fail(v, "address of a local struct is passed to something other than its own method")
			}
		case *ssa.MakeInterface:
			if !isError(v.Type()) {
				return l.fail(ref, "unsupported use of the address of a local struct")
			}
		case *ssa.Return:
			// Every pointer result of l.f is new, so the caller takes over.
			if err := l.checkReturned(v, a); err != nil {
				return err
			}
		default:
			return l.fail(ref, "unsupported use of the address of a local struct")
		}
	}
	if c := unorderedWrite(l.f, a, func(c *ssa.Call) [][]int {
		if f := structCall(c, a); f != nil {
			return receiverWrites(f, map[*ssa.Function]bool{})
		}
		return nil
	}); c != nil {
		return l.fail(c, unorderedRead)
	}
	return nil
}

// callsStruct returns the variable whose struct is the receiver of c.
func (l *lowering) callsStruct(c *ssa.Call) ssa.Value {
	if len(c.Call.Args) != 0 && !c.Call.IsInvoke() && l.structs[c.Call.Args[0]] != 0 && structCall(c, c.Call.Args[0]) != nil {
		return c.Call.Args[0]
	}
	return nil
}

// validateLocalStructs replays the stores and calls on every path. A method
// must get the contents that the earlier ones left. Which contents a plain
// field read uses is trusted, as it is for local structs without calls.
func (b *bodyValidator) validateLocalStructs() error {
	found := false
	if err := b.replayStructs(b.p.Entry, nil, &found, 0, func(n *Node, states []*Expr) error {
		if n.Kind == "return" && !b.returnsStates(n, states) {
			return fmt.Errorf("a returned struct loses a store or call")
		}
		return nil
	}); err != nil {
		return err
	}
	if !found && len(b.p.NewResults) == 0 {
		return fmt.Errorf("no method is called on a local struct")
	}
	return nil
}

// replayStructs passes the contents at each exit to final.
func (b *bodyValidator) replayStructs(n *Node, states []*Expr, found *bool, depth int, final func(*Node, []*Expr) error) error {
	if err := b.charge(1+len(states)+len(n.ReceiverStores), depth); err != nil {
		return err
	}
	if err := b.checkNilUses(n, depth); err != nil {
		return err
	}
	var calls []*Expr
	for _, e := range n.Checks {
		if e.Op == "call" && (b.p.callee(e.ID).ReadOnlyReceiver || b.p.callee(e.ID).WritableReceiver) {
			calls = append(calls, e)
		}
	}
	fresh := b.p.newStructs(n)
	states = slices.Clone(states)
	for i, s := range n.ReceiverStores {
		fail := func(problem string) error { return fmt.Errorf("local struct store %d %s", i, problem) }
		if s.Local < 1 || s.Local > maxIRDepth || s.Field != 0 || s.Value == nil {
			return fail("is malformed")
		}
		for len(states) < s.Local {
			states = append(states, nil)
		}
		state := &states[s.Local-1]
		switch {
		case *state == unreachable:
			return fail("names a pointer that is nil or a copy")
		case *state == nil && !s.Call && len(s.Path) == 0 && slices.ContainsFunc(fresh, func(e *Expr) bool { return reflect.DeepEqual(e, s.Value) }):
			// A call returned this struct. No other number can stand for it.
			j := slices.IndexFunc(fresh, func(e *Expr) bool { return reflect.DeepEqual(e, s.Value) })
			fresh = slices.Delete(fresh, j, j+1)
			*state, *found = s.Value, true
		case *state == nil:
			// Paths can reach different variables, so numbers can have gaps.
			if _, ok := b.p.Records[s.Value.Type]; !ok || s.Call || len(s.Path) != 0 || !b.zero(s.Value) {
				return fail("does not start from a zero struct")
			}
			if err := b.expr(s.Value, s.Value.Type, depth+1); err != nil {
				return err
			}
			*state = s.Value
		case s.Call:
			if len(s.Path) != 0 || len(calls) == 0 {
				return fail("has no call")
			}
			e := calls[0]
			q := b.p.callee(e.ID)
			calls, *found = calls[1:], true
			if q.Step != nil || !reflect.DeepEqual(e.Args[0], *state) {
				return fail("calls a method on other contents")
			}
			next := *state
			if q.WritableReceiver {
				next = e
				if last := len(q.Results) - 1; last > 0 {
					next = &Expr{Op: "extract", Type: q.Results[last], ID: last, Args: []*Expr{e}}
				}
			}
			if !reflect.DeepEqual(s.Value, next) {
				return fail("loses what a method wrote")
			}
			*state = next
		default:
			dest := state
			for _, index := range s.Path {
				fields := b.p.Records[(*dest).Type].Fields
				if index < 0 || index >= len(fields) || fields[index].Name == "_" {
					return fail("has an invalid path")
				}
				if err := b.charge(len(fields), depth); err != nil {
					return err
				}
				*dest = replayFields(*dest, fields)
				dest = &(*dest).Args[index]
			}
			if err := b.expr(s.Value, (*dest).Type, depth+1); err != nil {
				return err
			}
			*dest = s.Value
		}
	}
	if len(calls) != 0 {
		return fmt.Errorf("call of a pointer method on something other than a local struct")
	}
	if n.Kind == "branch" {
		facts := b.facts
		defer func() { b.facts = facts }()
		b.facts = learn(facts, n.Cond, true)
		if err := b.replayStructs(n.Yes, states, found, depth+1, final); err != nil {
			return err
		}
		b.facts = learn(facts, n.Cond, false)
		return b.replayStructs(n.No, states, found, depth+1, final)
	}
	if final != nil {
		return final(n, states)
	}
	return nil
}

func (b *bodyValidator) zero(e *Expr) bool {
	switch {
	case e == nil:
		return false
	case e.Op == "struct":
		return !slices.ContainsFunc(e.Args, func(x *Expr) bool { return !b.zero(x) })
	case isArray(e.Type):
		return e.Op == "zero-array"
	}
	return reflect.DeepEqual(e, zeroLiteral(e.Type))
}

// lent reports whether p calls q on one of its own structs, so that p itself
// meets what q assumes about its receiver.
func (p *Program) lent(q *Program) bool { return q.receiverMethod() && !p.receiverMethod() }

func (p *Program) receiverMethod() bool { return p.ReadOnlyReceiver || p.WritableReceiver }
