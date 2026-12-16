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

type unwindState struct {
	frame     *ssa.Function
	caller    *unwindState
	afterCall []ssa.Instruction
	values    bindings
	refs      map[ssa.Value]ssa.Value
	indirect  map[ssa.Value]ssa.Value
	store     bindings
	boxes     map[ssa.Value]*unwindPayload // makeInterface or recover, including a present nil
	stack     []*ssa.Defer
	exitSite  Location
	payload   *unwindPayload
	resume    []ssa.Instruction
}

func (s unwindState) fork() unwindState {
	return s.withStore(maps.Clone(s.store))
}

// A callee may branch. Resume each path with its own copy of the saved caller.
func (s unwindState) withStore(store bindings) unwindState {
	s.values = maps.Clone(s.values)
	s.refs = maps.Clone(s.refs)
	s.indirect = maps.Clone(s.indirect)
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
	s := newUnwindFrame(f, bindings{})
	for i, x := range f.Params {
		t := "uint64"
		if i != 0 {
			t = l.typ(x.Type())
		}
		p.Inputs = append(p.Inputs, t)
		arg := &Expr{Op: "arg", Type: t, ID: i}
		if i == 0 {
			s.refs[x] = x
			s.store[x] = arg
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
	if result == nil || len(s.stack) != 0 {
		return nil, fmt.Errorf("incomplete unwind")
	}
	n := &Node{Kind: "return", Values: []*Expr{boolLiteral(s.payload != nil), panicValue, result, s.store[l.f.Params[0]]}}
	l.p.locations.exits[n] = s.exitSite
	return n, nil
}

func newUnwindFrame(f *ssa.Function, store bindings) unwindState {
	return unwindState{frame: f, values: bindings{}, indirect: map[ssa.Value]ssa.Value{}, refs: map[ssa.Value]ssa.Value{}, store: store, boxes: map[ssa.Value]*unwindPayload{}}
}

// A direct leaf writer borrows scalar cells. Keep its locals and defer
// registrations private and share only the addressed store with its caller.
func (l *lowering) unwindCall(s unwindState, call *ssa.Call, rest []ssa.Instruction, depth int) (*Node, error) {
	f, ok := call.Call.Value.(*ssa.Function)
	if !ok || f == l.f || f.Pkg != l.f.Pkg || f.Parent() != nil || f.Synthetic != "" || len(f.Blocks) == 0 ||
		f.Signature.Recv() != nil || f.Signature.Variadic() || f.Signature.Results().Len() != 0 || f.TypeParams().Len() != 0 || len(f.TypeArgs()) != 0 {
		return nil, l.fail(call, "expected direct unwind writer")
	}
	child := newUnwindFrame(f, s.store)
	child.caller, child.afterCall = &s, rest
	for i, param := range f.Params {
		arg := call.Call.Args[i]
		switch {
		case types.Identical(param.Type(), l.f.Params[0].Type()):
			if isNilCell(arg) {
				child.refs[param] = arg
			} else if ref := s.refs[arg]; ref != nil {
				child.refs[param] = ref
			} else {
				return nil, l.fail(call, "unknown unwind address")
			}
		case types.Identical(param.Type(), types.Typ[types.Uint64]), types.Identical(param.Type(), types.Typ[types.Bool]):
			child.values[param] = l.value(s.values, arg)
			if child.values[param] == nil {
				return nil, l.fail(call, "unknown unwind argument")
			}
		default:
			return nil, l.fail(call, "unsupported unwind parameter")
		}
	}
	return l.unwindPath(child, f.Blocks[0].Instrs, depth+1)
}

func isNilCell(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.IsNil() && types.Identical(c.Type(), types.NewPointer(types.Typ[types.Uint64]))
}

func (l *lowering) unwindFault(s unwindState, inst ssa.Instruction, depth int) (*Node, error) {
	if s.caller == nil || inst.Parent() != s.frame {
		return nil, l.fail(inst, "unsupported nil access during unwind")
	}
	s.payload = &unwindPayload{fault: inst}
	return l.unwindPanic(s, inst, depth)
}

func (l *lowering) unwindPanic(s unwindState, inst ssa.Instruction, depth int) (*Node, error) {
	s.exitSite = l.site(inst)
	if s.frame.Recover != nil {
		s.resume = s.frame.Recover.Instrs
	}
	return l.unwindNext(s, depth)
}

// Execute the most recent registration. SSA operands remain bound to their
// registration-time values. Captured addresses observe later writes.
func (l *lowering) unwindNext(s unwindState, depth int) (*Node, error) {
	if len(s.stack) == 0 {
		if s.payload != nil {
			if s.caller != nil {
				caller := s.caller.withStore(s.store)
				caller.payload, caller.exitSite = s.payload, s.exitSite
				caller.resume = caller.frame.Recover.Instrs
				return l.unwindNext(caller, depth+1)
			}
			return l.unwindOutcome(s, nil)
		}
		code := s.resume
		s.resume = nil
		return l.unwindPath(s, code, depth+1)
	}
	i := len(s.stack) - 1
	d := s.stack[i]
	s.stack = s.stack[:i]
	f := d.Call.StaticCallee()
	bind := func(dest, src ssa.Value) bool {
		if ref := s.refs[src]; ref != nil {
			s.refs[dest] = ref
			return true
		}
		s.values[dest] = l.value(s.values, src)
		return s.values[dest] != nil
	}
	if c, ok := d.Call.Value.(*ssa.MakeClosure); ok {
		for j, x := range c.Bindings {
			if !bind(f.FreeVars[j], x) {
				return nil, l.fail(d, "unsupported capture")
			}
		}
	}
	for j, x := range d.Call.Args {
		if !bind(f.Params[j], x) {
			return nil, l.fail(d, "unsupported deferred argument")
		}
	}
	return l.unwindPath(s, f.Blocks[0].Instrs, depth+1)
}

func (l *lowering) unwindPath(s unwindState, code []ssa.Instruction, depth int) (*Node, error) {
	if depth > maxIRDepth {
		return nil, fmt.Errorf("cyclic or excessive unwind control flow")
	}
	val := l.operands(s.values)
	for i, inst := range code {
		if !l.work.charge(1, maxIRSize) {
			return nil, l.fail(inst, "excessive unwind work")
		}
		switch x := inst.(type) {
		case *ssa.Alloc:
			t := x.Type().Underlying().(*types.Pointer).Elem()
			s.refs[x] = x
			switch {
			case types.Identical(t, types.Typ[types.Uint64]):
				s.store[x] = unwindZero()
			case types.Identical(t, types.Typ[types.Bool]):
				s.store[x] = boolLiteral(false)
			case types.Identical(t, l.f.Params[0].Type()):
				delete(s.store, x)
			default:
				return nil, l.fail(x, "unsupported local")
			}
			continue
		case *ssa.Store:
			if isNilCell(s.refs[x.Addr]) || isNilCell(x.Addr) {
				return l.unwindFault(s, x, depth)
			}
			if a := s.refs[x.Addr]; a != nil {
				if v := val(x.Val); v != nil {
					s.store[a] = v
					continue
				}
				if ref := s.refs[x.Val]; ref != nil {
					s.indirect[a] = ref
					continue
				}
			}
		case *ssa.UnOp:
			if x.Op == token.MUL {
				if isNilCell(s.refs[x.X]) || isNilCell(x.X) {
					return l.unwindFault(s, x, depth)
				}
				if ref := s.indirect[s.refs[x.X]]; ref != nil {
					s.refs[x] = ref
					continue
				}
				if a := s.refs[x.X]; a != nil && s.store[a] != nil {
					s.values[x] = s.store[a]
					continue
				}
			}
		case *ssa.MakeClosure:
			if x.Parent() == s.frame {
				continue
			}
		case *ssa.Defer:
			f := x.Call.StaticCallee()
			if x.Parent() == s.frame && f != nil && f.Parent() == s.frame && len(f.Blocks) > 0 && !f.Signature.Variadic() && f.Signature.Results().Len() == 0 && x.DeferStack == nil {
				s.stack = append(s.stack, x)
				continue
			}
		case *ssa.RunDefers:
			if x.Parent() == s.frame {
				s.resume = code[i+1:]
				return l.unwindNext(s, depth)
			}
		case *ssa.MakeInterface:
			if types.Identical(x.X.Type(), types.Typ[types.Uint64]) && val(x.X) != nil {
				s.boxes[x] = &unwindPayload{word: val(x.X)}
				continue
			}
		case *ssa.Panic:
			if x.Parent() == s.frame && s.boxes[x.X] != nil {
				s.payload = s.boxes[x.X]
				return l.unwindPanic(s, x, depth)
			}
		case *ssa.Call:
			if x.Parent() == l.f {
				return l.unwindCall(s, x, code[i+1:], depth)
			}
			if b, ok := x.Call.Value.(*ssa.Builtin); ok && b.Name() == "recover" && x.Parent() != s.frame {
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
			if x.Parent() != s.frame {
				return l.unwindNext(s, depth)
			}
			if s.caller != nil {
				caller := s.caller.withStore(s.store)
				return l.unwindPath(caller, s.afterCall, depth+1)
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
