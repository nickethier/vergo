package core

import (
	"errors"
	"fmt"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// readOnlyAnalysis proves that a method and everything it calls treat the
// receiver as an immutable snapshot. It checks each use of the receiver's
// address. Ordinary lowering checks every other instruction.
type readOnlyAnalysis struct {
	skips     *skipSet
	concrete  map[*ssa.Parameter]types.Type // types behind interface parameters
	completed map[*ssa.Function]*types.Named
	active    map[*ssa.Function]bool
}

func (a *readOnlyAnalysis) method(f *ssa.Function) (*types.Named, error) {
	if named := a.completed[f]; named != nil {
		return named, nil
	}
	if a.active[f] || len(a.active) >= 32 {
		return nil, refusal{fmt.Errorf("%s: recursive or excessively deep read-only receiver call", f), errLimit}
	}
	if f.Pkg == nil || f.Parent() != nil || f.Synthetic != "" {
		return nil, fmt.Errorf("%s: expected a declared read-only pointer method", f)
	}
	named, err := a.receiver(f)
	if err != nil {
		return nil, &instructionError{
			position: f.Prog.Fset.PositionFor(f.Pos(), false),
			code:     "unsupported_receiver",
			message:  fmt.Sprintf("%s: %s", f, err),
			feature:  FeatureMethod,
		}
	}
	buildBody(f)
	if len(f.Blocks) == 0 {
		return nil, fmt.Errorf("%s: missing SSA body", f)
	}
	if a.active == nil {
		a.active = make(map[*ssa.Function]bool)
		a.completed = make(map[*ssa.Function]*types.Named)
	}
	a.active[f] = true
	defer delete(a.active, f)
	if writesReceiver(f) {
		return nil, fmt.Errorf("%s: expected a method that does not change its receiver", f)
	}
	l := lowering{f: f}
	if err := a.skips.check(&l); err != nil {
		return nil, err
	}
	recv := f.Params[0]
	for _, ref := range *recv.Referrers() {
		switch v := ref.(type) {
		case *ssa.FieldAddr:
			// writesReceiver is false, so no use is a store.
			if !localAccesses(v, true) {
				return nil, l.fail(v, "receiver field address escapes or aliases")
			}
		case *ssa.UnOp:
			if v.Op != token.MUL {
				return nil, l.fail(v, "unsupported receiver use").because(errBorrow)
			}
		case *ssa.Call:
			callee, ok := receiverCall(v, recv)
			if !ok {
				return nil, l.fail(v, "receiver passed to something other than its own method")
			}
			if _, err := a.method(callee); err != nil {
				return nil, l.readOnlyCallError(v, callee, err)
			}
		case *ssa.Return:
			reason := "from a method that does not change its receiver"
			if len(v.Results) > 1 {
				reason = "beside another result"
			}
			return nil, l.resultError(f.Signature.Results().At(slices.Index(v.Results, ssa.Value(recv))), reason)
		default:
			if nilTest(ref, recv) {
				continue // Lowering decides whether the receiver can be nil here.
			}
			return nil, l.fail(ref, "unsupported receiver use").because(errBorrow)
		}
	}
	a.completed[f] = named
	return named, nil
}

func methodReceiver(sig *types.Signature) (*types.Named, error) {
	if sig.Recv() == nil {
		return nil, fmt.Errorf("expected a pointer receiver")
	}
	return pointerReceiver(sig.Recv().Type())
}

// receiver returns the struct that f gets through its receiver, or through its
// first parameter if f borrows that.
func (a *readOnlyAnalysis) receiver(f *ssa.Function) (*types.Named, error) {
	switch {
	case borrowsStruct(f):
		return pointerReceiver(f.Signature.Params().At(0).Type())
	case borrowsInterface(f) && len(f.Params) != 0 && a.concrete[f.Params[0]] != nil:
		return pointerReceiver(a.concrete[f.Params[0]])
	}
	return methodReceiver(f.Signature)
}

// borrows reports whether calls of the ordinary function f lend it a struct.
func (g *graph) borrows(f *ssa.Function) bool {
	if g.loggers && ordinaryFunction(f) && isLogger(f.Signature.Params().At(0).Type()) {
		return false // It is a value here.
	}
	return borrowsStruct(f) || f.Signature.Recv() == nil && len(f.Params) != 0 && g.readOnly.concrete[f.Params[0]] != nil
}

// borrowsStruct reports whether f is an ordinary function whose first parameter
// is a pointer to a struct, as in decode(r *bytes.Reader). A caller that follows
// the struct can call it like a method. The same checks then hold inside f.
func borrowsStruct(f *ssa.Function) bool {
	return ordinaryFunction(f) && structPointer(f.Signature.Params().At(0).Type()) != nil
}

// ordinaryFunction reports whether f is a plain function with a parameter. Its
// package may not be built yet.
func ordinaryFunction(f *ssa.Function) bool {
	return f.Signature.Recv() == nil && f.Signature.TypeParams().Len() == 0 && !f.Signature.Variadic() && f.Parent() == nil && f.Pkg != nil &&
		f.Synthetic == "" && f.Signature.Params().Len() != 0
}

// receiverCall resolves a call of a pointer method on recv itself, or of a
// function that borrows it. The receiver may not also be another argument,
// because the callee would then hold two names for the same struct. Only
// knownInterfaces passes recv to a function that expects an interface.
func receiverCall(c *ssa.Call, recv ssa.Value) (*ssa.Function, bool) {
	f := c.Call.StaticCallee()
	if f == nil || f.Signature.Recv() == nil && !borrowsStruct(f) && !borrowsInterface(f) || c.Call.Args[0] != recv || slices.Contains(c.Call.Args[1:], recv) {
		return nil, false
	}
	return f, true
}

// onReceiver reports whether c calls a pointer method on the receiver of the
// method being lowered.
func (l *lowering) onReceiver(c *ssa.Call) bool {
	if l.readOnly == nil && !l.p.WritableReceiver {
		return false
	}
	_, ok := receiverCall(c, l.f.Params[0])
	return ok
}

// receiverStable reports whether v is the address of a field of the receiver,
// or a value that receiverRead can read again.
func (l *lowering) receiverStable(v ssa.Value) bool {
	if l.readOnly == nil && !l.p.WritableReceiver {
		return false
	}
	return l.receiverRead(v) != nil || len(receiverPath(v, l.f.Params[0])) != 0
}

// receiverRead returns the address from which v reads a part of the receiver
// that the method never changes, or a slice of which it changes only elements.
// Reading it again gives the same value.
func (l *lowering) receiverRead(v ssa.Value) ssa.Value {
	load, ok := v.(*ssa.UnOp)
	if !ok || load.Op != token.MUL {
		return nil
	}
	if l.readOnly != nil && load.X == l.readOnly {
		return load.X
	}
	if l.readOnly == nil && !l.p.WritableReceiver {
		return nil
	}
	if l.heldIn(v).kept {
		return load.X // Its elements can change, and then every use sees them.
	}
	path := receiverPath(load.X, l.f.Params[0])
	if len(path) == 0 || slices.ContainsFunc(l.receiverStores, func(store []int) bool { return overlaps(path, store) }) {
		return nil
	}
	return load.X
}

// pureBuiltin accepts the builtins that lowering turns into expressions.
func pureBuiltin(c *ssa.Call) bool {
	b, ok := c.Call.Value.(*ssa.Builtin)
	return ok && (b.Name() == "len" || b.Name() == "min" || b.Name() == "max" || b.Name() == "delete" || b.Name() == "clear")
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
		cause: err, position: detail.position,
		code:    "unsupported_callee",
		message: fmt.Sprintf("read-only receiver call from %s to %s: %s", l.f, callee, detail.message),
		feature: detail.feature,
	}
}
