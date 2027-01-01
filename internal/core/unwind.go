package core

import (
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

const UnwindAdapter = "unwind-outcome"
const UnwindKey = "unwind"

const UnwindAssumption = "Input zero is the initial contents of an exclusively accessible non-nil *uint64. Outputs are (panicked, uint64 panic payload, result, final contents). The inactive payload or result is zero."

func unwindSignature(s *types.Signature) bool {
	if s.Recv() != nil || s.TypeParams().Len() != 0 || s.Params().Len() == 0 || s.Results().Len() != 1 || !types.Identical(s.Results().At(0).Type(), types.Typ[types.Uint64]) {
		return false
	}
	if !types.Identical(s.Params().At(0).Type(), types.NewPointer(types.Typ[types.Uint64])) {
		return false
	}
	for i := 1; i < s.Params().Len(); i++ {
		t := s.Params().At(i).Type()
		if !types.Identical(t, types.Typ[types.Uint64]) && !types.Identical(t, types.Typ[types.Bool]) {
			return false
		}
	}
	return true
}

func (p *Program) validUnwindBoundary() bool {
	return len(p.Inputs) > 0 && p.Inputs[0] == "uint64" && !slices.ContainsFunc(p.Inputs, func(t string) bool { return t != "uint64" && t != "bool" }) &&
		slices.Equal(p.Results, []string{"bool", "uint64", "uint64", "uint64"}) && len(p.Records) == 0
}

// Specialize an acyclic stack of deferred calls at each exit. Values are
// immutable SSA snapshots. Addresses refer into the path's shared store,
// including Go's result slot. A nil payload means no active panic.
type unwindPayload struct {
	word  *Expr
	fault ssa.Instruction // opaque runtime fault, cannot assert to uint64
}

// Keep the nil payload distinct from an explicit panic carrying zero.
// The exit site follows an unrecovered panic across frame boundaries.
type unwindExit struct {
	payload  *unwindPayload
	exitSite Location
}

// The same deferred closure can run twice. Its previous allocation may
// still be reachable through a captured pointer when the next call starts.
// Retain the SSA site but give each allocation a distinct store key.
type unwindAllocation struct{ *ssa.Alloc }

type unwindStore struct {
	cells    bindings
	indirect map[ssa.Value]frameSlot // captured *uint64 variables
}

// Bind operands at registration, before any subsequent writes. Captured
// references resolve against the store at invocation, including named results.
type unwindInvocation struct {
	fn   *ssa.Function
	args map[ssa.Value]frameSlot
}

type unwindState struct {
	frame    *ssa.Function
	active   []*ssa.Function
	deferred bool // only a directly invoked defer is eligible to recover
	ret      frameContinuation[unwindStore, unwindExit]
	values   bindings
	refs     map[ssa.Value]frameSlot // a present zero slot is a known nil pointer
	store    unwindStore
	boxes    map[ssa.Value]*unwindPayload // makeInterface or recover, including a present nil
	stack    []unwindInvocation
	unwindExit
	resume []ssa.Instruction
}

func (s unwindState) fork() unwindState {
	return s.withStore(unwindStore{maps.Clone(s.store.cells), maps.Clone(s.store.indirect)})
}

// A callee may branch. Resume each path with its own copy of the saved caller.
func (s unwindState) withStore(store unwindStore) unwindState {
	s.values = maps.Clone(s.values)
	s.refs = maps.Clone(s.refs)
	s.store = store
	s.boxes = maps.Clone(s.boxes)
	s.stack = slices.Clone(s.stack)
	return s
}

func unwindZero() *Expr { return &Expr{Op: "const", Type: "uint64", Value: "0"} }

func (g *graph) lowerUnwind(f *ssa.Function) (*Program, error) {
	p := &Program{Version: wireVersion(unwindOutcome), Bits: g.bits, Package: f.Pkg.Pkg.Path(), Function: f.Name(), Results: []string{"bool", "uint64", "uint64", "uint64"}}
	l := lowering{graph: g, f: f, p: p}
	l.initLocations()
	s := newUnwindFrame(f, unwindStore{bindings{}, make(map[ssa.Value]frameSlot)})
	s.active = []*ssa.Function{f}
	for i, x := range f.Params {
		t := "uint64"
		if i != 0 {
			t = l.typ(x.Type())
		}
		p.Inputs = append(p.Inputs, t)
		arg := &Expr{Op: "arg", Type: t, ID: i}
		if i == 0 {
			s.refs[x] = liveCell(x, t)
			s.store.cells[x] = arg
		} else {
			s.values[x] = arg
		}
	}
	var err error
	p.Entry, err = l.unwindPath(s, f.Blocks[0].Instrs, 0)
	return p, err
}

func (l *lowering) unwindOutcome(s unwindState, result *Expr) (*Node, error) {
	panicValue := unwindZero()
	if s.payload != nil {
		panicValue = s.payload.word
		if panicValue == nil {
			return nil, l.fail(s.payload.fault, "unrecovered runtime fault in unwind")
		}
		result = unwindZero()
	}
	post := s.refs[l.f.Params[0]].load(s.store.cells)
	if post == nil || result == nil || len(s.stack) != 0 {
		return nil, fmt.Errorf("incomplete unwind")
	}
	n := &Node{Kind: "return", Values: []*Expr{boolLiteral(s.payload != nil), panicValue, result, post}}
	l.p.locations.exits[n] = s.exitSite
	return n, nil
}

func newUnwindFrame(f *ssa.Function, store unwindStore) unwindState {
	return unwindState{frame: f, values: bindings{}, refs: map[ssa.Value]frameSlot{}, store: store, boxes: map[ssa.Value]*unwindPayload{}}
}

func (s unwindState) address(v ssa.Value) (frameSlot, bool) {
	if isNilCell(v) {
		return frameSlot{}, true
	}
	slot, ok := s.refs[v]
	return slot, ok
}

// Direct writers and deferred closures share the same binding rule.
// SSA already evaluated all explicit arguments at this instruction.
func (l *lowering) bindUnwind(s unwindState, c *ssa.CallCommon, f *ssa.Function) (unwindInvocation, bool) {
	inv := unwindInvocation{f, make(map[ssa.Value]frameSlot)}
	bind := func(dst, src ssa.Value) bool {
		if ref, ok := s.address(src); ok {
			inv.args[dst] = ref
			return true
		}
		v := l.value(s.values, src)
		if v == nil || (v.Type != "uint64" && v.Type != "bool") {
			return false
		}
		inv.args[dst] = frozenValue(v)
		return true
	}
	if closure, ok := c.Value.(*ssa.MakeClosure); ok {
		for i, x := range closure.Bindings {
			if !bind(f.FreeVars[i], x) {
				return inv, false
			}
		}
	}
	for i, x := range c.Args {
		if !bind(f.Params[i], x) {
			return inv, false
		}
	}
	return inv, true
}

func (inv unwindInvocation) enter(store unwindStore) unwindState {
	child := newUnwindFrame(inv.fn, store)
	for dst, slot := range inv.args {
		if slot.frozen != nil {
			child.values[dst] = slot.load(store.cells)
		} else {
			child.refs[dst] = slot
		}
	}
	return child
}

// A writer shares only addressed storage with its caller. Each normal
// exit resumes the caller suffix. Panic exits bypass it and run the caller's
// remaining defers, even when an intermediate writer has no defer itself.
func (l *lowering) unwindCall(s unwindState, call *ssa.Call, rest []ssa.Instruction, depth int) (*Node, error) {
	f, ok := call.Call.Value.(*ssa.Function)
	if !ok || slices.Contains(s.active, f) || f.Pkg != l.f.Pkg || f.Parent() != nil || f.Synthetic != "" || len(f.Blocks) == 0 ||
		f.Signature.Recv() != nil || f.Signature.Variadic() || f.Signature.Results().Len() != 0 || f.TypeParams().Len() != 0 || len(f.TypeArgs()) != 0 {
		return nil, l.fail(call, "expected direct unwind writer")
	}
	for _, param := range f.Params {
		t := param.Type()
		if !types.Identical(t, l.f.Params[0].Type()) && !types.Identical(t, types.Typ[types.Uint64]) && !types.Identical(t, types.Typ[types.Bool]) {
			return nil, l.fail(call, "unsupported unwind parameter")
		}
	}
	inv, ok := l.bindUnwind(s, &call.Call, f)
	if !ok {
		return nil, l.fail(call, "unknown unwind argument")
	}
	child := inv.enter(s.store)
	child.active = append(s.active, f)
	child.ret = func(after unwindStore, exit unwindExit, d int) (*Node, error) {
		caller := s.withStore(after)
		if exit.payload == nil {
			return l.unwindPath(caller, rest, d)
		}
		caller.unwindExit = exit
		return l.startDefers(caller, d)
	}
	return l.unwindPath(child, f.Blocks[0].Instrs, depth+1)
}

func isNilCell(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.IsNil() && types.Identical(c.Type(), types.NewPointer(types.Typ[types.Uint64]))
}

func (l *lowering) unwindFault(s unwindState, inst ssa.Instruction, depth int) (*Node, error) {
	if s.ret == nil || s.deferred {
		return nil, l.fail(inst, "unsupported nil access during unwind")
	}
	s.payload = &unwindPayload{fault: inst}
	return l.unwindPanic(s, inst, depth)
}

func (l *lowering) unwindPanic(s unwindState, inst ssa.Instruction, depth int) (*Node, error) {
	s.exitSite = l.site(inst)
	return l.startDefers(s, depth)
}

func (l *lowering) startDefers(s unwindState, depth int) (*Node, error) {
	if s.frame.Recover != nil {
		s.resume = s.frame.Recover.Instrs
	}
	return l.unwindNext(s, depth)
}

// A deferred function has its own SSA environment. Its continuation
// resumes the stack with the updated store and any still active panic.
func (l *lowering) unwindNext(s unwindState, depth int) (*Node, error) {
	if n := len(s.stack); n > 0 {
		inv := s.stack[n-1]
		s.stack = s.stack[:n-1]
		child := inv.enter(s.store)
		child.deferred = true
		child.unwindExit = s.unwindExit
		child.ret = func(after unwindStore, exit unwindExit, d int) (*Node, error) {
			caller := s.withStore(after)
			caller.unwindExit = exit
			return l.unwindNext(caller, d)
		}
		return l.unwindPath(child, inv.fn.Blocks[0].Instrs, depth+1)
	}
	if s.payload != nil {
		if s.ret != nil {
			return s.ret(s.store, s.unwindExit, depth+1)
		}
		return l.unwindOutcome(s, nil)
	}
	code := s.resume
	s.resume = nil
	return l.unwindPath(s, code, depth+1)
}

func (l *lowering) unwindPath(s unwindState, code []ssa.Instruction, depth int) (*Node, error) {
	if depth > maxIRDepth {
		return nil, refusal{fmt.Errorf("cyclic or excessive unwind control flow"), errLimit}
	}
	val := l.operands(s.values)
	for i, inst := range code {
		if !l.work.charge(1, maxIRSize) {
			return nil, l.fail(inst, "excessive unwind work").because(errLimit)
		}
		switch x := inst.(type) {
		case *ssa.Alloc:
			key := &unwindAllocation{x}
			t := x.Type().Underlying().(*types.Pointer).Elem()
			switch {
			case types.Identical(t, types.Typ[types.Uint64]):
				s.refs[x] = liveCell(key, "uint64")
				s.store.cells[key] = unwindZero()
			case types.Identical(t, types.Typ[types.Bool]):
				s.refs[x] = liveCell(key, "bool")
				s.store.cells[key] = boolLiteral(false)
			case types.Identical(t, l.f.Params[0].Type()):
				s.refs[x] = liveCell(key, "*uint64")
				s.store.indirect[key] = frameSlot{}
			default:
				return nil, l.fail(x, "unsupported local")
			}
			continue
		case *ssa.Store:
			if slot, ok := s.address(x.Addr); ok {
				if slot.key == nil {
					return l.unwindFault(s, x, depth)
				}
				if slot.typ == "*uint64" {
					if ref, ok := s.address(x.Val); ok {
						s.store.indirect[slot.key] = ref
						continue
					}
				} else if slot.write(s.store.cells, val(x.Val)) {
					continue
				}
			}
		case *ssa.UnOp:
			if slot, ok := s.address(x.X); x.Op == token.MUL && ok {
				if slot.key == nil {
					return l.unwindFault(s, x, depth)
				}
				if ref, ok := s.store.indirect[slot.key]; ok {
					s.refs[x] = ref
					continue
				}
				if v := slot.load(s.store.cells); v != nil {
					s.values[x] = v
					continue
				}
			}
		case *ssa.MakeClosure:
			if !s.deferred {
				continue
			}
		case *ssa.Defer:
			f := x.Call.StaticCallee()
			if !s.deferred && f != nil && f.Parent() == s.frame && len(f.Blocks) > 0 && !f.Signature.Variadic() && f.Signature.Results().Len() == 0 && x.DeferStack == nil {
				inv, ok := l.bindUnwind(s, &x.Call, f)
				if !ok {
					return nil, l.fail(x, "unsupported deferred binding")
				}
				s.stack = append(s.stack, inv)
				continue
			}
		case *ssa.RunDefers:
			if !s.deferred {
				s.resume = code[i+1:]
				return l.unwindNext(s, depth)
			}
		case *ssa.MakeInterface:
			if types.Identical(x.X.Type(), types.Typ[types.Uint64]) && val(x.X) != nil {
				s.boxes[x] = &unwindPayload{word: val(x.X)}
				continue
			}
		case *ssa.Panic:
			if !s.deferred && s.boxes[x.X] != nil {
				s.payload = s.boxes[x.X]
				return l.unwindPanic(s, x, depth)
			}
		case *ssa.Call:
			if !s.deferred {
				return l.unwindCall(s, x, code[i+1:], depth)
			}
			if b, ok := x.Call.Value.(*ssa.Builtin); ok && b.Name() == "recover" {
				s.boxes[x] = s.payload
				s.payload = nil
				continue
			}
		case *ssa.TypeAssert:
			if _, ok := s.boxes[x.X]; ok && x.CommaOk && types.Identical(x.AssertedType, types.Typ[types.Uint64]) {
				continue
			}
		case *ssa.Extract:
			if a, ok := x.Tuple.(*ssa.TypeAssert); ok {
				var v *Expr
				if payload := s.boxes[a.X]; payload != nil {
					v = payload.word
				}
				if x.Index == 1 {
					s.values[x] = boolLiteral(v != nil)
				} else if v == nil {
					s.values[x] = unwindZero()
				} else {
					s.values[x] = v
				}
				continue
			}
		case *ssa.BinOp:
			if v, ok := s.boxes[x.X]; ok {
				if c, ok := x.Y.(*ssa.Const); ok && c.IsNil() && (x.Op == token.EQL || x.Op == token.NEQ) {
					s.values[x] = boolLiteral((v == nil) == (x.Op == token.EQL))
					continue
				}
			}
			switch x.Op {
			case token.ADD, token.SUB, token.MUL, token.EQL, token.NEQ, token.LSS, token.GTR:
				if e := l.binary(x, val); e != nil {
					s.values[x] = e
					continue
				}
			}
		case *ssa.Jump:
			return l.unwindPath(s, x.Block().Succs[0].Instrs, depth+1)
		case *ssa.If:
			if c := val(x.Cond); c != nil {
				return walkBranch(&Node{}, c, s, unwindState.fork, func(path unwindState, edge int) (*Node, error) {
					return l.unwindPath(path, x.Block().Succs[edge].Instrs, depth+1)
				})
			}
		case *ssa.Return:
			if s.ret != nil {
				return s.ret(s.store, s.unwindExit, depth+1)
			}
			// Recovery resumes at a synthetic return. Preserve the initiating
			// panic location even after its payload has been consumed.
			if s.exitSite.Line == 0 {
				s.exitSite = l.site(x)
			}
			return l.unwindOutcome(s, val(x.Results[0]))
		}
		return nil, l.fail(inst, "unsupported unwind operation")
	}
	return nil, fmt.Errorf("unterminated unwind block")
}
