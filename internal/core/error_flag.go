package core

import (
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// Erased operations have no residual call in the IR. Retain their source
// assumptions even for discarded results and after JSON replay. These flags
// can add obligations only. Source correspondence requires fresh extraction.
type erasedOperations uint8

const (
	erasedItoa erasedOperations = 1 << iota
	erasedNew
	erasedConcat
)

// Model only whether an error result is non-nil. No inspection, equality
// between errors, or conversion to a concrete Go error is supported.
const errorFlag = "error.nonNil"

func isError(t types.Type) bool {
	return types.Identical(t, types.Universe.Lookup("error").Type())
}

// Discard only total, unobservable message construction. The SSA walk still
// evaluates the inputs (including their checks) before visiting each call.
// A message cannot escape this sublanguage into a supported Go result.
func messagePart(v ssa.Value) bool {
	switch x := v.(type) {
	case *ssa.Const:
		return x.Value != nil && x.Value.Kind() == constant.String
	case *ssa.BinOp:
		return x.Op == token.ADD && types.Identical(x.Type(), types.Typ[types.String])
	case *ssa.Call:
		return standardCall(x, "strconv", "Itoa")
	}
	return false
}

func standardCall(c *ssa.Call, pkg, name string) bool {
	f := c.Call.StaticCallee()
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == pkg && f.Pkg.Func(name) == f && len(c.Call.Args) == 1
}
