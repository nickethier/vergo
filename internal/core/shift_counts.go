package core

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

const untypedCount = "the shift count is computed from constants without a type: give it one, as in 1 << (int(7) >> x)"

// checkShiftCounts refuses a shift such as
//
//	1 << (-7 >> x)
//
// whose count is a shift of a constant without a type. Compiled code gives the
// count the type int and panics if it is negative. The SSA package converts it to
// uint, which would make it a large number.
func (l *lowering) checkShiftCounts() error {
	for inst := range instructions(l.f) {
		v, ok := inst.(*ssa.BinOp)
		if !ok || v.Op != token.SHL && v.Op != token.SHR {
			continue
		}
		if c, ok := v.Y.(*ssa.Convert); ok {
			if t, ok := c.X.Type().(*types.Basic); ok && t.Info()&types.IsUntyped != 0 {
				return l.fail(v, untypedCount)
			}
		}
	}
	return nil
}
