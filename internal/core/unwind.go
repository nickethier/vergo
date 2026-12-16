package core

import (
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

const UnwindAdapter = "unwind-outcome"
const UnwindKey = "unwind"

const UnwindAssumption = "Input zero is the initial contents of an exclusively accessible non-nil *uint64. Outputs are (panicked, uint64 panic payload, result, final contents). The inactive payload or result is zero."

func (p *Program) HasUnwind() bool { return p.Version == 10 }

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
		slices.Equal(p.Results, []string{"bool", "uint64", "uint64", "uint64"}) && len(p.Records) == 0 && len(p.Callees) == 0 && !p.Recursive && !p.Writable && !p.ReadOnlyReceiver && !p.WritableReceiver && p.Step == nil
}

// Specialize an acyclic stack of deferred calls at each exit. Values are
// immutable SSA snapshots. Addresses refer into the path's shared store,
// including Go's result slot. A nil payload means no active panic.
type unwindState struct {
	values   bindings
	refs     map[ssa.Value]ssa.Value
	indirect map[ssa.Value]ssa.Value
	store    bindings
	boxes    bindings // makeInterface or recover, including a present nil
	stack    []*ssa.Defer
	exitSite Location
	payload  *Expr
	resume   []ssa.Instruction
}

func (s unwindState) fork() unwindState {
	s.values = maps.Clone(s.values)
	s.refs = maps.Clone(s.refs)
	s.indirect = maps.Clone(s.indirect)
	s.store = maps.Clone(s.store)
	s.boxes = maps.Clone(s.boxes)
	s.stack = slices.Clone(s.stack)
	return s
}

func unwindBool(b bool) *Expr { return &Expr{Op: "const", Type: "bool", Value: strconv.FormatBool(b)} }
func unwindZero() *Expr       { return &Expr{Op: "const", Type: "uint64", Value: "0"} }

func (g *graph) lowerUnwind(f *ssa.Function) (*Program, error) {
	p := &Program{Version: 10, Bits: g.bits, Package: f.Pkg.Pkg.Path(), Function: f.Name(), Results: []string{"bool", "uint64", "uint64", "uint64"}}
	l := lowering{graph: g, f: f, p: p}
	l.initLocations()
	s := unwindState{values: bindings{}, indirect: map[ssa.Value]ssa.Value{}, refs: map[ssa.Value]ssa.Value{}, store: bindings{}, boxes: bindings{}}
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
	panicValue := s.payload
	if panicValue == nil {
		panicValue = unwindZero()
	} else {
		result = unwindZero()
	}
	if result == nil || len(s.stack) != 0 {
		return nil, fmt.Errorf("incomplete unwind")
	}
	n := &Node{Kind: "return", Values: []*Expr{unwindBool(s.payload != nil), panicValue, result, s.store[l.f.Params[0]]}}
	l.p.locations.exits[n] = s.exitSite
	return n, nil
}

// Execute the most recent registration. SSA operands remain bound to their
// registration-time values. Captured addresses observe later writes.
func (l *lowering) unwindNext(s unwindState, depth int) (*Node, error) {
	if len(s.stack) == 0 {
		if s.payload != nil {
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
	val := func(v ssa.Value) *Expr { return l.value(s.values, v) }
	for i, inst := range code {
		l.work++
		if l.work > maxIRSize {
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
				s.store[x] = unwindBool(false)
			case types.Identical(t, l.f.Params[0].Type()):
				delete(s.store, x)
			default:
				return nil, l.fail(x, "unsupported local")
			}
			continue
		case *ssa.Store:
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
			if x.Parent() == l.f {
				continue
			}
		case *ssa.Defer:
			f := x.Call.StaticCallee()
			if x.Parent() == l.f && f != nil && f.Parent() == l.f && len(f.Blocks) > 0 && !f.Signature.Variadic() && f.Signature.Results().Len() == 0 && x.DeferStack == nil {
				s.stack = append(s.stack, x)
				continue
			}
		case *ssa.RunDefers:
			if x.Parent() == l.f {
				s.resume = code[i+1:]
				return l.unwindNext(s, depth)
			}
		case *ssa.MakeInterface:
			if types.Identical(x.X.Type(), types.Typ[types.Uint64]) && val(x.X) != nil {
				s.boxes[x] = val(x.X)
				continue
			}
		case *ssa.Panic:
			if x.Parent() == l.f && s.boxes[x.X] != nil {
				s.payload = s.boxes[x.X]
				s.exitSite = l.site(x)
				s.resume = l.f.Recover.Instrs
				return l.unwindNext(s, depth)
			}
		case *ssa.Call:
			if b, ok := x.Call.Value.(*ssa.Builtin); ok && b.Name() == "recover" && x.Parent() != l.f {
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
				v := s.boxes[a.X]
				if x.Index == 1 {
					s.values[x] = unwindBool(v != nil)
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
					s.values[x] = unwindBool((v == nil) == (x.Op == token.EQL))
					continue
				}
			}
			switch x.Op {
			case token.ADD, token.SUB, token.MUL, token.EQL, token.NEQ, token.LSS, token.GTR:
				if a, b := val(x.X), val(x.Y); a != nil && b != nil {
					s.values[x] = &Expr{Op: x.Op.String(), Type: l.typ(x.Type()), Args: []*Expr{a, b}}
					continue
				}
			}
		case *ssa.Jump:
			return l.unwindPath(s, x.Block().Succs[0].Instrs, depth+1)
		case *ssa.If:
			if c := val(x.Cond); c != nil {
				succ := x.Block().Succs
				yes, err := l.unwindPath(s.fork(), succ[0].Instrs, depth+1)
				if err != nil {
					return nil, err
				}
				no, err := l.unwindPath(s, succ[1].Instrs, depth+1)
				if err != nil {
					return nil, err
				}
				return &Node{Kind: "branch", Cond: c, Yes: yes, No: no}, nil
			}
		case *ssa.Return:
			if x.Parent() != l.f {
				return l.unwindNext(s, depth)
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
