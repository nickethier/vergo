package core

import (
	"errors"
	"fmt"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

func readOnlyScalar(t types.Type) string {
	if _, ok := t.Underlying().(*types.Basic); !ok {
		return ""
	}
	return primitive(types.Default(types.Unalias(t)))
}

func snapshotReceiver(recv types.Type) (*types.Named, error) {
	ptr, ok := types.Unalias(recv).(*types.Pointer)
	if !ok {
		return nil, fmt.Errorf("expected a declared pointer receiver on a named struct")
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || named.TypeParams().Len() != 0 || named.Obj().Pkg() == nil || named.Obj().Parent() != named.Obj().Pkg().Scope() {
		return nil, fmt.Errorf("expected a declared pointer receiver on a non-generic named struct")
	}
	if _, ok := named.Underlying().(*types.Struct); !ok {
		return nil, fmt.Errorf("expected a struct receiver")
	}
	// Walk even fields the method never reads. A hidden reference would make
	// the snapshot depend on memory outside the receiver.
	seen := map[*types.Named]bool{}
	var visit func(*types.Named, int) error
	visit = func(n *types.Named, depth int) error {
		if depth > maxIRDepth {
			return fmt.Errorf("receiver exceeds depth limit")
		}
		if seen[n] {
			return nil
		}
		seen[n] = true
		for field := range n.Underlying().(*types.Struct).Fields() {
			if readOnlyScalar(field.Type()) != "" {
				continue
			}
			child, ok := types.Unalias(field.Type()).(*types.Named)
			if ok && child.TypeParams().Len() == 0 && child.Obj().Pkg() != nil && child.Obj().Parent() == child.Obj().Pkg().Scope() {
				if _, ok := child.Underlying().(*types.Struct); ok {
					if err := visit(child, depth+1); err != nil {
						return fmt.Errorf("receiver field %s: %w", field.Name(), err)
					}
					continue
				}
			}
			return fmt.Errorf("receiver field %s has unsupported scalar type or record %s", field.Name(), field.Type())
		}
		return nil
	}
	if err := visit(named, 0); err != nil {
		return nil, err
	}
	return named, nil
}

func readOnlyMethodSignature(sig *types.Signature) (*types.Named, error) {
	if sig.Recv() == nil {
		return nil, fmt.Errorf("expected a pointer receiver")
	}
	named, err := snapshotReceiver(sig.Recv().Type())
	if err != nil {
		return nil, err
	}
	if sig.Params().Len() != 0 || sig.Results().Len() != 1 || readOnlyScalar(sig.Results().At(0).Type()) == "" {
		return nil, fmt.Errorf("read-only pointer method requires no explicit arguments and one scalar result")
	}
	return named, nil
}

// Keep analysis of the receiver separate from mutable local addresses. Every
// instruction in the static call graph must preserve the receiver snapshot.
type readOnlyAnalysis struct {
	completed map[*ssa.Function]*types.Named
	active    map[*ssa.Function]bool
}

func (a *readOnlyAnalysis) method(f *ssa.Function) (*types.Named, error) {
	if named := a.completed[f]; named != nil {
		return named, nil
	}
	if a.active[f] || len(a.active) >= 32 {
		return nil, fmt.Errorf("%s: recursive or excessively deep read-only receiver call", f)
	}
	if f.Pkg == nil || f.Parent() != nil || f.Synthetic != "" {
		return nil, fmt.Errorf("%s: expected a declared read-only pointer method", f)
	}
	named, err := readOnlyMethodSignature(f.Signature)
	if err != nil {
		return nil, &instructionError{
			position: f.Prog.Fset.PositionFor(f.Pos(), false),
			code:     "unsupported_receiver",
			message:  fmt.Sprintf("%s: %s", f, err),
		}
	}
	f.Pkg.Build()
	if len(f.Blocks) == 0 {
		return nil, fmt.Errorf("%s: missing SSA body", f)
	}
	if a.active == nil {
		a.active = make(map[*ssa.Function]bool)
		a.completed = make(map[*ssa.Function]*types.Named)
	}
	a.active[f] = true
	defer delete(a.active, f)
	l := lowering{f: f}
	recv := f.Params[0]
	for _, block := range f.Blocks {
		for _, succ := range block.Succs {
			if succ.Dominates(block) {
				return nil, l.fail(block.Instrs[len(block.Instrs)-1], "read-only receiver method requires acyclic control")
			}
		}
		for _, inst := range block.Instrs {
			switch v := inst.(type) {
			case *ssa.FieldAddr:
				if v.X != recv {
					return nil, l.fail(v, "expected a direct read-only receiver field address")
				}
			case *ssa.UnOp:
				if v.Op == token.MUL {
					if addr, ok := v.X.(*ssa.FieldAddr); !ok || addr.X != recv {
						return nil, l.fail(v, "expected a direct read-only receiver field load")
					}
				} else if !scalarOperands(v) {
					return nil, l.fail(v, "unsupported non-scalar use in read-only receiver method")
				}
			case *ssa.Call:
				callee := v.Call.StaticCallee()
				if callee == nil || len(v.Call.Args) != 1 || v.Call.Args[0] != recv {
					return nil, l.fail(v, "expected a static read-only method call on the same receiver")
				}
				if _, err := a.method(callee); err != nil {
					return nil, l.readOnlyCallError(v, callee, err)
				}
			case *ssa.Store:
				return nil, l.fail(v, "store in read-only receiver method")
			case *ssa.BinOp, *ssa.Phi, *ssa.ChangeType, *ssa.Convert, *ssa.If, *ssa.Return, *ssa.Jump:
				if !scalarOperands(inst) {
					return nil, l.fail(inst, "unsupported non-scalar use in read-only receiver method")
				}
			default:
				return nil, l.fail(inst, "unsupported instruction in read-only receiver method")
			}
		}
	}
	a.completed[f] = named
	return named, nil
}

func scalarOperands(inst ssa.Instruction) bool {
	if v, ok := inst.(ssa.Value); ok && readOnlyScalar(v.Type()) == "" {
		return false
	}
	var operands [4]*ssa.Value
	for _, v := range inst.Operands(operands[:0]) {
		if *v != nil && readOnlyScalar((*v).Type()) == "" {
			return false
		}
	}
	return true
}

func (l *lowering) readOnlyCallError(c *ssa.Call, callee *ssa.Function, err error) error {
	var detail *instructionError
	if !errors.As(err, &detail) {
		detail = l.fail(c, err.Error())
	}
	return &instructionError{
		position: detail.position,
		code:     "unsupported_callee",
		message:  fmt.Sprintf("read-only receiver call from %s to %s: %s", l.f, callee, detail.message),
	}
}

func (l *lowering) readOnlyField(env bindings, inst ssa.Instruction) bool {
	if l.readOnly == nil {
		return false
	}
	switch v := inst.(type) {
	case *ssa.FieldAddr:
		return v.X == l.readOnly
	case *ssa.UnOp:
		if addr, ok := v.X.(*ssa.FieldAddr); ok && v.Op == token.MUL && addr.X == l.readOnly {
			env[v] = l.field(env[l.readOnly], addr.Field)
			return true
		}
	}
	return false
}
