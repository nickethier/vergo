package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"slices"

	"golang.org/x/tools/go/ssa"
)

const literalOrder = "map literal with a computed key before a constant one, which may be the same key"

// checkLiteral rejects a map literal in which the order of the entries matters
// and Go adds them in another order than the instructions do. For
// map[int]int{k: 1, 2: 3}, the compiler first adds the entries that are
// constant. The language does not say which entry stays if k is 2.
func (l *lowering) checkLiteral(m *ssa.MakeMap) error {
	var literal *ast.CompositeLit
	for _, n := range syntaxAt(l.f.Syntax(), m.Pos()) {
		if x, ok := n.(*ast.CompositeLit); ok && x.Lbrace == m.Pos() {
			literal = x
		}
	}
	if literal == nil && l.f.Syntax() != nil {
		return nil
	}
	entries := map[token.Pos]*ssa.MapUpdate{}
	for _, ref := range *m.Referrers() {
		if x, ok := ref.(*ssa.MapUpdate); ok && x.Map == m {
			entries[x.Pos()] = x
		}
	}
	var order []token.Pos
	if literal == nil {
		for at := range entries { // A copy without syntax. Any write can be an entry.
			order = append(order, at)
		}
		slices.Sort(order)
	} else {
		for _, x := range literal.Elts {
			if x, ok := x.(*ast.KeyValueExpr); ok {
				order = append(order, x.Colon)
			}
		}
	}
	computed := false
	var before []constant.Value
	for _, at := range order {
		x := entries[at]
		if x == nil {
			return l.fail(m, "map literal with an entry that could not be found")
		}
		key, ok := x.Key.(*ssa.Const)
		if !ok || key.Value == nil {
			computed = true
			continue
		}
		// Two equal constants cannot both be constants in the source.
		if computed || slices.ContainsFunc(before, func(v constant.Value) bool { return constant.Compare(v, token.EQL, key.Value) }) {
			return l.fail(x, literalOrder)
		}
		before = append(before, key.Value)
	}
	return nil
}
