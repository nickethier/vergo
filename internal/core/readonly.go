package core

import (
	"errors"
	"fmt"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

func readOnlyMethodSignature(sig *types.Signature) (*types.Named, error) {
	if sig.Recv() == nil {
		return nil, fmt.Errorf("expected a pointer receiver")
	}
	named, err := pointerReceiver(sig.Recv().Type())
	if err != nil {
		return nil, err
	}
	if sig.Params().Len() != 0 || sig.Results().Len() != 1 || !isReceiverScalar(sig.Results().At(0).Type()) {
		return nil, fmt.Errorf("read-only pointer method requires no explicit arguments and one scalar result")
	}
	return named, nil
}

// Keep analysis of the receiver separate from mutable local addresses. Every
// instruction in the static call graph must preserve the receiver snapshot.
type readOnlyAnalysis struct {
	skips     *skipSet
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
			feature:  FeatureMethod,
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
	if err := a.skips.check(&l); err != nil {
		return nil, err
	}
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
				if len(receiverPath(v, recv)) == 0 {
					return nil, l.fail(v, "expected a direct read-only receiver field address")
				}
			case *ssa.IndexAddr:
				// The base is an array field or a slice loaded from one.
				if _, field := v.X.(*ssa.FieldAddr); !field && !snapshotOperand(v.X.Type()) || !localAccesses(v, false) {
					return nil, l.fail(v, "expected a direct read-only element access")
				}
			case *ssa.UnOp:
				if v.Op == token.MUL {
					if _, element := v.X.(*ssa.IndexAddr); !element && len(receiverPath(v.X, recv)) == 0 {
						return nil, l.fail(v, "expected a direct read-only receiver field load")
					}
				} else if !operandTypes(v, snapshotOperand) {
					return nil, l.fail(v, "unsupported operand in read-only receiver method")
				}
			case *ssa.Call:
				if pureBuiltin(v) && operandTypes(v, snapshotOperand) {
					continue
				}
				callee := v.Call.StaticCallee()
				if callee == nil || len(v.Call.Args) != 1 || v.Call.Args[0] != recv {
					return nil, l.fail(v, "expected a static read-only method call on the same receiver")
				}
				if _, err := a.method(callee); err != nil {
					return nil, l.readOnlyCallError(v, callee, err)
				}
			case *ssa.Store:
				return nil, l.fail(v, "store in read-only receiver method")
			case *ssa.BinOp, *ssa.Phi, *ssa.ChangeType, *ssa.Convert, *ssa.If, *ssa.Return, *ssa.Jump, *ssa.Index, *ssa.Slice:
				if !operandTypes(inst, snapshotOperand) {
					return nil, l.fail(inst, "unsupported operand in read-only receiver method")
				}
			default:
				return nil, l.fail(inst, "unsupported instruction in read-only receiver method")
			}
		}
	}
	a.completed[f] = named
	return named, nil
}

// pureBuiltin accepts the builtins that lowering turns into expressions.
func pureBuiltin(c *ssa.Call) bool {
	b, ok := c.Call.Value.(*ssa.Builtin)
	return ok && (b.Name() == "len" || b.Name() == "min" || b.Name() == "max")
}

// snapshotOperand accepts immutable values: scalars, strings, arrays and the
// contents of slices. Lowering rejects writes through a slice.
func snapshotOperand(t types.Type) bool {
	return isReceiverScalar(t) || isCollection(primitive(types.Unalias(t)))
}

func operandTypes(inst ssa.Instruction, accept func(types.Type) bool) bool {
	if v, ok := inst.(ssa.Value); ok && !accept(v.Type()) {
		return false
	}
	var operands [4]*ssa.Value
	for _, v := range inst.Operands(operands[:0]) {
		if _, builtin := (*v).(*ssa.Builtin); *v != nil && !builtin && !accept((*v).Type()) {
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
		feature:  detail.feature,
	}
}
