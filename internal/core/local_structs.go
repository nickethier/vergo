package core

import (
	"errors"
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
func (p *Program) localStructs() bool {
	c := p.capabilities()
	return c == branchStores || c == explicitFuel|branchStores|loopControl
}

// lendsStructs reports whether p does more with its local structs than keep them
// from one pass of a loop to the next: it calls a method on one or returns one.
// Only then does the address of a struct matter.
func (p *Program) lendsStructs() bool {
	var calls func(n *Node) bool
	calls = func(n *Node) bool {
		return n != nil && (slices.ContainsFunc(n.ReceiverStores, func(s ReceiverStore) bool { return s.Call }) || calls(n.Yes) || calls(n.No))
	}
	return p.Step == nil || len(p.NewResults) != 0 || calls(p.Entry) || calls(p.Step) || slices.ContainsFunc(p.Blocks, func(b Block) bool { return calls(b.Body) })
}

// findLocalStructs numbers the variables that hold such a struct from 1. It also
// numbers the new structs that l.f returns or gets from a call. With loops, it
// also numbers the structs that a loop may have to keep.
func (l *lowering) findLocalStructs(loops bool) error {
	if l.p.WritableReceiver || l.p.ReadOnlyReceiver || l.pointers || loops && l.p.Writable {
		return nil // A method can call pointer methods only on its receiver.
	}
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			a, ok := inst.(ssa.Value)
			if !ok || l.ignored[a] {
				continue
			}
			switch v := inst.(type) {
			case *ssa.Alloc:
				if !callsOwnMethod(v) && (len(l.p.NewResults) == 0 || !returned(v)) {
					continue
				}
				if l.p.Writable && wrapped(v) != nil {
					continue // findScalarLocals lends a number to its methods.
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
			if l.header != nil {
				return l.fail(inst, "pointer to a local struct used in a function with a loop").because(errBorrow)
			}
			if l.p.Writable || l.p.hasMemory() || l.callback != nil || l.borrow != nil {
				return l.fail(inst, "pointer to a local struct used in an unsupported context").because(errBorrow)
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

// structCall returns the pointer method that ref calls on the struct at a, or
// the function that borrows it.
func structCall(ref ssa.Instruction, a ssa.Value) *ssa.Function {
	c, ok := ref.(*ssa.Call)
	if !ok {
		return nil
	}
	f, ok := receiverCall(c, a)
	if !ok {
		return nil
	}
	if _, err := methodReceiver(f.Signature); f.Signature.Recv() != nil && err != nil {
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
				return l.fail(v, "address of a local struct is stored").because(errBorrow)
			}
		case *ssa.UnOp:
			if v.Op != token.MUL {
				return l.fail(v, "unsupported use of the address of a local struct").because(errBorrow)
			}
		case *ssa.FieldAddr:
			if !localAccesses(v, true) {
				return l.fail(v, "unsupported use of the address of a field in a local struct").because(errBorrow)
			}
		case *ssa.Call:
			if structCall(v, a) == nil {
				return l.fail(v, "address of a local struct is passed to something other than its own method").because(errBorrow)
			}
		case *ssa.MakeInterface:
			if !isError(v.Type()) {
				return l.fail(ref, "unsupported use of the address of a local struct").because(errBorrow)
			}
		case *ssa.Return:
			// Every pointer result of l.f is new, so the caller takes over.
			if err := l.checkReturned(v, a); err != nil {
				return err
			}
		default:
			return l.fail(ref, "unsupported use of the address of a local struct").because(errBorrow)
		}
	}
	if c := unorderedWrite(l.f, a, func(c *ssa.Call) [][]int {
		if f := structCall(c, a); f != nil {
			return receiverWrites(f, map[*ssa.Function]bool{})
		}
		return nil
	}); c != nil {
		return l.fail(c, unorderedRead).because(errHandover)
	}
	return nil
}

// makesStruct reports whether c returns a new struct that l.f follows.
func (l *lowering) makesStruct(c *ssa.Call) bool {
	return l.structs[c] != 0 || slices.ContainsFunc(*c.Referrers(), func(ref ssa.Instruction) bool {
		x, ok := ref.(*ssa.Extract)
		return ok && l.structs[x] != 0
	})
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
	if b.p.joined {
		return nil // Both programs passed. The joined body has no complete log.
	}
	found := false
	final := func(n *Node, states []*Expr) error {
		if n.Kind == "return" && !b.returnsStates(n, states) {
			return fmt.Errorf("a returned struct loses a store or call")
		}
		if n.Kind == "next" && !b.keepsStates(n, states) {
			return refusal{fmt.Errorf("a loop loses a store to a local struct"), errors.Join(errBorrow, errStore)}
		}
		return nil
	}
	states, err := b.p.slotStates()
	if err != nil {
		return err
	}
	if err := b.replayStructs(b.p.Entry, nil, &found, 0, final); err != nil {
		return err
	}
	if b.p.Step != nil {
		if err := b.replayStructs(b.p.Step, states, &found, 0, final); err != nil {
			return fmt.Errorf("step: %w", err)
		}
		found = found || slices.ContainsFunc(states, func(s *Expr) bool { return s != nil })
	} else if len(b.p.StructSlots) != 0 {
		return fmt.Errorf("struct slots without a loop")
	}
	if !found && len(b.p.NewResults) == 0 {
		return refusal{fmt.Errorf("no method is called on a local struct"), errBorrow}
	}
	return nil
}

// slotStates returns the contents of each local struct at the start of a visit.
func (p *Program) slotStates() ([]*Expr, error) {
	states := make([]*Expr, len(p.StructSlots))
	used := map[int]bool{}
	for i, slot := range p.StructSlots {
		if slot == -1 {
			continue
		}
		if slot < 0 || slot >= len(p.Slots) || used[slot] {
			return nil, refusal{fmt.Errorf("invalid slot of local struct %d", i+1), errBorrow}
		}
		if _, ok := p.Records[p.Slots[slot]]; !ok {
			return nil, refusal{fmt.Errorf("invalid slot of local struct %d", i+1), errBorrow}
		}
		used[slot] = true
		states[i] = &Expr{Op: "slot", Type: p.Slots[slot], ID: slot}
	}
	return states, nil
}

// keepsStates reports whether n gives each struct to the next visit as the log
// left it, or as a zero struct before the function has made it.
func (b *bodyValidator) keepsStates(n *Node, states []*Expr) bool {
	for i, slot := range b.p.StructSlots {
		switch {
		case slot == -1:
		case i >= len(states) || states[i] == nil:
			if !b.zero(n.Values[slot]) {
				return false
			}
		case states[i] == unreachable || !reflect.DeepEqual(n.Values[slot], states[i]):
			return false
		}
	}
	return true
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
		made := -1
		if !s.Call && len(s.Path) == 0 {
			made = slices.IndexFunc(fresh, func(e *Expr) bool { return reflect.DeepEqual(e, s.Value) })
		}
		switch {
		case *state == unreachable:
			return fail("names a pointer that is nil or a copy")
		case made >= 0:
			// A call returned this struct. No other number can stand for it. The
			// number can have a struct already, from an earlier pass of a loop.
			fresh = slices.Delete(fresh, made, made+1)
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
			if q.Step != nil && !b.p.OwnFuel || !reflect.DeepEqual(e.Args[0], *state) {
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
		return refusal{fmt.Errorf("call of a pointer method on something other than a local struct"), errBorrow}
	}
	if len(fresh) != 0 {
		return fmt.Errorf("a struct that a call returned has no number")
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
