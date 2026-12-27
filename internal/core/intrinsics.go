package core

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// The compiler replaces calls of some functions of the standard library by code
// of its own. Vergo translates the Go code of these functions, so both have to
// agree. TestIntrinsics lists them.

var carryFunctions = []string{"Add", "Add64", "Sub", "Sub64"}

const (
	carryKey        = "carry"
	carryAssumption = "The carry or borrow input of a function of math/bits must be 0 or 1. Go defines no result for any other number, and compiled code can return another one than the model."
)

// replacesCarry reports whether f is one of the functions of math/bits that add
// or subtract with a carry. For a carry other than 0 or 1, Go defines no result.
// The Go code adds the whole carry, but the compiler's code only asks whether it
// is zero. Add32 and Sub32 always run their Go code.
func replacesCarry(f *ssa.Function) bool {
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "math/bits" && f.Pkg.Func(f.Name()) == f &&
		slices.Contains(carryFunctions, f.Name())
}

// checkCarry refuses a call of f by c whose carry could be another number than 0
// or 1. Inside math/bits, Add and Sub only pass on what their callers gave them.
func (l *lowering) checkCarry(env bindings, f *ssa.Function, c *ssa.Call) error {
	if !replacesCarry(f) || replacesCarry(l.f) || len(c.Call.Args) != 3 {
		return nil
	}
	carry := c.Call.Args[2]
	if e := l.value(env, carry); isBit(carry, map[*ssa.Phi]bool{}) || e != nil && e.Op == "const" && (e.Value == "0" || e.Value == "1") {
		return nil
	}
	return l.fail(c, fmt.Sprintf("call of bits.%s with a carry that is not clearly 0 or 1, for which Go defines no result", f.Name()))
}

// isBit reports whether v is always 0 or 1. A phi in seen is one if its other
// edges are, because a loop starts with one of them.
func isBit(v ssa.Value, seen map[*ssa.Phi]bool) bool {
	switch x := v.(type) {
	case *ssa.Const:
		if x.Value == nil || x.Value.Kind() != constant.Int {
			return false
		}
		n, exact := constant.Int64Val(x.Value)
		return exact && (n == 0 || n == 1)
	case *ssa.Phi:
		if seen[x] {
			return true
		}
		seen[x] = true
		return !slices.ContainsFunc(x.Edges, func(e ssa.Value) bool { return !isBit(e, seen) })
	case *ssa.ChangeType:
		return isBit(x.X, seen)
	case *ssa.Convert:
		b, ok := x.Type().Underlying().(*types.Basic)
		return ok && b.Info()&types.IsInteger != 0 && isBit(x.X, seen)
	case *ssa.BinOp:
		switch x.Op {
		case token.AND:
			// What one side assumes about phis says nothing if that side is no bit.
			return isBit(x.X, maps.Clone(seen)) || isBit(x.Y, seen)
		case token.OR, token.XOR:
			return isBit(x.X, seen) && isBit(x.Y, seen)
		}
	case *ssa.Extract:
		c, ok := x.Tuple.(*ssa.Call)
		return ok && x.Index == 1 && replacesCarry(c.Call.StaticCallee())
	}
	return false
}

// boolToNumber recognizes the function behind crypto/subtle that turns true into
// 1 and false into 0. Its Go code only panics, because the compiler replaces
// every call.
func boolToNumber(f *ssa.Function) bool {
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "crypto/internal/constanttime" && f.Name() == "boolToUint8" && f.Pkg.Func(f.Name()) == f
}

// numberOfBool lowers a call of boolToUint8.
func (l *lowering) numberOfBool(env bindings, c *ssa.Call) *Expr {
	if !boolToNumber(c.Call.StaticCallee()) {
		return nil
	}
	b := l.value(env, c.Call.Args[0])
	if b == nil || b.Type != "bool" {
		return nil
	}
	number := func(n string) *Expr { return &Expr{Op: "const", Type: "uint8", Value: n} }
	switch {
	case b.Op == "const" && b.Value == "true":
		return number("1")
	case b.Op == "const":
		return number("0")
	}
	return &Expr{Op: "lookup", Type: "uint8", Args: []*Expr{b, boolLiteral(true), number("1"), number("0")}}
}
