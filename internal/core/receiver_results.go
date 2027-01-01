package core

import (
	"fmt"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// A method with a pointer receiver can return the receiver, so that calls can
// be chained, as in b.Name("x").Limit(3). The result is a second name for the
// same struct, not a new value. Its callers then use the receiver in its place,
// and the model of the method leaves the result out.

const (
	ReturnsReceiverAssumptionKey = "returns_receiver"
	ReturnsReceiverAssumption    = "The Go method returns its receiver, the same pointer on every path. The model has no separate result for it and gives the final contents of the receiver."
)

// buildBody makes f's body available, with the results of such calls replaced.
// Nothing reads f's instructions concurrently, and a second visit finds nothing
// left to replace.
func buildBody(f *ssa.Function) {
	f.Pkg.Build()
	replaceReceiverResults(f, map[*ssa.Function]bool{})
}

func replaceReceiverResults(f *ssa.Function, active map[*ssa.Function]bool) {
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			c, ok := inst.(*ssa.Call)
			if !ok || len(*c.Referrers()) == 0 {
				continue
			}
			callee := c.Call.StaticCallee()
			if callee == nil || !returnsReceiverIn(callee, active) || !types.Identical(c.Type(), c.Call.Args[0].Type()) {
				continue
			}
			recv := c.Call.Args[0]
			for _, ref := range *c.Referrers() {
				for _, operand := range ref.Operands(nil) {
					if *operand == ssa.Value(c) {
						*operand = recv
						if refs := recv.Referrers(); refs != nil {
							*refs = append(*refs, ref)
						}
					}
				}
			}
			*c.Referrers() = nil
		}
	}
}

// returnsReceiver reports whether the only result of the method f is its own
// pointer receiver, on every path.
func returnsReceiver(f *ssa.Function) bool {
	return returnsReceiverIn(f, map[*ssa.Function]bool{})
}

func returnsReceiverIn(f *ssa.Function, active map[*ssa.Function]bool) bool {
	sig := f.Signature
	if active[f] || len(active) >= 32 || f.Pkg == nil || f.Synthetic != "" || !returnsReceiverType(sig) {
		return false
	}
	active[f] = true
	defer delete(active, f)
	f.Pkg.Build()
	replaceReceiverResults(f, active)
	found := false
	for _, b := range f.Blocks {
		if len(b.Instrs) == 0 {
			return false
		}
		if ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok {
			if ret.Results[0] != ssa.Value(f.Params[0]) {
				return false
			}
			found = true
		}
	}
	return found
}

// returnsReceiverType reports whether a method with this signature may return
// its receiver. Only SSA can tell whether it does.
func returnsReceiverType(sig *types.Signature) bool {
	return hasPointerReceiver(sig) && sig.Results().Len() == 1 && types.Identical(sig.Results().At(0).Type(), sig.Recv().Type())
}

// resultError rejects a pointer result of l.f.
func (l *lowering) resultError(v *types.Var, reason string) error {
	return &instructionError{position: l.f.Prog.Fset.PositionFor(v.Pos(), false), cause: errResult, code: "unsupported_result", message: fmt.Sprintf("unsupported result %s, %s", v.Type(), reason), feature: FeaturePointer}
}
