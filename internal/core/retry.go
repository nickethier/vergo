package core

import (
	"errors"
	"fmt"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// These causes are private to lowering. A refusal can inform several
// independent attempts without adding anything to its public diagnostic.
var (
	errBorrow        = errors.New("local or borrowed struct")
	errStore         = errors.New("collection store")
	errLoopValue     = errors.New("loop state")
	errSharedSlice   = errors.New("shared slice")
	errStale         = errors.New("overwritten element")
	errAddress       = errors.New("indirect collection access")
	errStoreAddress  = errors.New("unsupported store address")
	errLimit         = errors.New("model size limit")
	errNilSlice      = errors.New("nil slice comparison")
	errNilMap        = errors.New("nil map comparison")
	errUnmodeled     = errors.New("missing model")
	errArgument      = errors.New("argument without model")
	errResult        = errors.New("result without model")
	errMapType       = errors.New("map operand")
	errInterfaceType = errors.New("missing interface variant")
	errOpenInterface = errors.New("open interface")
	errIdentity      = errors.New("unknown error identity")
	errMessage       = fmt.Errorf("error text: %w", errUnmodeled)
	errOutsideResult = errors.New("outside result")
	errHandover      = errors.New("outside access or unordered read")
	errHandsMemory   = errors.New("interface containing memory")
	errPlainCall     = errors.New("plain outside call")
	errReturnedList  = errors.New("unresolved function list or result")
	errFunctionUse   = errors.New("unfollowed function use")
)

// A validation error can lack an instruction and still guide a retry.
type refusal struct {
	error
	reason error
}

func (e refusal) Unwrap() []error { return []error{e.error, e.reason} }

func hasReason(err error, reasons ...error) bool {
	for _, r := range reasons {
		if errors.Is(err, r) {
			return true
		}
	}
	return false
}

func sharedSlice(err error) bool {
	return hasReason(err, errSharedSlice, errSharedElement, errElementAppend)
}

func retryBorrow(err error) bool {
	return hasReason(err, errBorrow, errStoreAddress) || sharedSlice(err)
}

func retryWrites(err error) bool {
	return hasReason(err, errStore, errLoopValue) || sharedSlice(err)
}

// Keep the actual field type for the recursive interface retry.
type omittedField struct{ typ types.Type }

func (e omittedField) Error() string { return "omitted field" }
func (e omittedField) Unwrap() error { return errUnmodeled }

func mapOperand(i ssa.Instruction) bool {
	if v, ok := i.(ssa.Value); ok && literalMap(v.Type()) {
		return true
	}
	var buf [8]*ssa.Value
	for _, v := range i.Operands(buf[:0]) {
		if *v != nil && literalMap((*v).Type()) {
			return true
		}
	}
	return false
}

func literalMap(t types.Type) bool {
	switch t := t.(type) {
	case *types.Map:
		return true
	case *types.Slice:
		return literalMap(t.Elem())
	case *types.Pointer:
		return literalMap(t.Elem())
	case *types.Array:
		return literalMap(t.Elem())
	}
	return false
}

func plainCall(c *ssa.Call) bool {
	f := c.Call.StaticCallee()
	if f == nil || f.Pkg == nil || f.Signature.Recv() != nil {
		return false
	}
	name := f.Pkg.Pkg.Path() + "." + f.Name()
	return isRandom(name) || slices.Contains(plainCalls, name)
}

func (l *lowering) unresolvedArgument(c *ssa.Call) *instructionError {
	e := l.fail(c, "unresolved argument")
	args := c.Call.Args
	// A static method takes its receiver before the explicit arguments.
	if f := c.Call.StaticCallee(); f != nil && f.Signature.Recv() != nil && len(args) != 0 {
		args = args[1:]
	}
	if len(args) != 0 {
		switch args[0].(type) {
		case *ssa.Alloc, *ssa.FieldAddr, *ssa.IndexAddr:
			return e.because(errBorrow)
		}
	}
	return e
}

func (l *lowering) localStorage(i ssa.Instruction) *instructionError {
	e := l.fail(i, "unsupported local storage or address use")
	if _, store := i.(*ssa.Store); store {
		return e.because(errStoreAddress)
	}
	return e.because(errBorrow)
}

func signatureFailure(f *ssa.Function, t types.Type, reason error) error {
	kind := "argument"
	if reason == errResult {
		kind = "result"
	}
	if literalMap(t) {
		reason = errors.Join(reason, errMapType)
	}
	return refusal{fmt.Errorf("%s: unsupported %s %s", f, kind, t), reason}
}
