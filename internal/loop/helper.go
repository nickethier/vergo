package loop

import (
	"fmt"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// extractHelper preserves the helper's actual arithmetic. The independent
// midpoint contract is proved later. Passing the shape check implies nothing
// about its result.
func (l *loader) extractHelper(block *ssa.BasicBlock, c *ssa.Call) (*Helper, error) {
	at := l.pos(c.Pos())
	fn, ok := c.Call.Value.(*ssa.Function)
	if !ok || fn.Pkg != l.fn.Pkg || fn.Parent() != nil || fn.Signature.Recv() != nil ||
		fn.Signature.TypeParams().Len() != 0 || len(fn.FreeVars) != 0 || len(fn.Blocks) != 1 ||
		fn.Signature.Variadic() || len(fn.Params) != 2 || len(c.Call.Args) != 2 ||
		fn.Signature.Results().Len() != 1 || !types.Identical(c.Type(), types.Typ[types.Int]) ||
		len(l.header.Succs) != 2 || block != l.header.Succs[0] || l.helper != nil ||
		c.Call.Args[0] != l.slots[0] || c.Call.Args[1] != l.slots[1] {
		return nil, fmt.Errorf("%s: expected a single direct local int helper call on (lo, hi) in the guarded block", at)
	}
	inner := &loader{fn: fn, values: map[ssa.Value]*Expr{
		fn.Params[0]: {Kind: "lo", Type: "int", Pos: l.pos(fn.Params[0].Pos())},
		fn.Params[1]: {Kind: "hi", Type: "int", Pos: l.pos(fn.Params[1].Pos())},
	}}
	var pending []*Expr
	for _, inst := range fn.Blocks[0].Instrs {
		pos := l.pos(inst.Pos())
		switch i := inst.(type) {
		case *ssa.BinOp:
			x, y := inner.value(i.X), inner.value(i.Y)
			if x == nil || y == nil || x.Type != "int" || y.Type != "int" ||
				!(i.Op == token.ADD || i.Op == token.SUB || (i.Op == token.QUO && y.Kind == "const" && y.Value != "0")) {
				return nil, fmt.Errorf("%s: unsupported helper arithmetic %s", pos, i)
			}
			e := &Expr{Kind: i.Op.String(), Type: "int", X: x, Y: y, Pos: pos}
			inner.values[i] = e
			pending = append(pending, e)
			continue
		case *ssa.Return:
			body := inner.value(i.Results[0])
			if body == nil || body.Type != "int" {
				return nil, fmt.Errorf("%s: missing int helper result", pos)
			}
			if err := checkOrder(pending, body); err != nil {
				return nil, err
			}
			return &Helper{Name: fn.Name(), Body: body}, nil
		}
		return nil, fmt.Errorf("%s: unsupported helper operation %s", pos, inst)
	}
	return nil, fmt.Errorf("%s: missing helper return", at)
}

// Validate already checked types, depth and arity. A helper must not refer
// to the enclosing function's slice or key.
func helperOnly(e *Expr) bool {
	switch e.Kind {
	case "lo", "hi", "const":
		return true
	case "+", "-", "/":
		return helperOnly(e.X) && helperOnly(e.Y)
	}
	return false
}
