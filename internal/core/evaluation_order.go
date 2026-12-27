package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// unorderedWrite returns a call that changes a part of the struct at root which
// the same expression or statement also reads directly. SSA reads the field
// first in c.n + c.inc(), but Go leaves the order open and the gc compiler
// reads it after the call. Go does order calls with each other.
//
// writes returns the field paths that a call may change, or nil if it changes
// nothing in the struct.
func unorderedWrite(f *ssa.Function, root ssa.Value, writes func(*ssa.Call) [][]int) *ssa.Call {
	type access struct {
		path []int
		at   []ast.Node // The syntax around the read, from the outside in.
	}
	var reads []access
	var calls []*ssa.Call
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.Call:
				if len(writes(v)) != 0 {
					calls = append(calls, v)
				}
			case *ssa.UnOp:
				if v.Op != token.MUL {
					continue
				}
				if from, path := arrayPath(v.X); from == root {
					reads = append(reads, access{path, syntaxAt(f.Syntax(), readPosition(v))})
				}
			}
		}
	}
	for _, c := range calls {
		at := syntaxAt(f.Syntax(), c.Pos())
		for _, r := range reads {
			if slices.ContainsFunc(writes(c), func(store []int) bool { return overlaps(r.path, store) }) && !sequenced(r.at, at, c.Pos()) {
				return c
			}
		}
	}
	return nil
}

// arrayPath is addressPath for an address that can lead through elements of
// arrays. The path then ends at the first array.
func arrayPath(addr ssa.Value) (ssa.Value, []int) {
	for {
		root, path := addressPath(addr)
		element, ok := root.(*ssa.IndexAddr)
		if !ok {
			return root, path
		}
		if _, ok := element.X.Type().Underlying().(*types.Slice); ok {
			return root, path
		}
		addr = element.X
	}
}

// readPosition finds where the source reads v. SSA gives no position to a load
// that the source leaves implicit, such as the copy for a value receiver, so
// use the instruction that takes the copy. An earlier statement may have taken
// the address, so its position is the last resort.
func readPosition(v *ssa.UnOp) token.Pos {
	if v.Pos().IsValid() {
		return v.Pos()
	}
	if rangeElement(v) {
		return v.X.Pos()
	}
	if refs := v.Referrers(); refs != nil && len(*refs) == 1 && (*refs)[0].Pos().IsValid() {
		return (*refs)[0].Pos()
	}
	switch v.X.(type) {
	case *ssa.FieldAddr, *ssa.IndexAddr:
		return v.X.Pos()
	}
	return token.NoPos
}

// rangeElement reports whether a range statement makes the load v of an element.
// SSA then gives the address the position of what the statement ranges over.
func rangeElement(v *ssa.UnOp) bool {
	a, ok := v.X.(*ssa.IndexAddr)
	return ok && !v.Pos().IsValid() && a.Pos() == a.X.Pos()
}

// syntaxAt returns the nodes that contain pos, from the outside in. A name in a
// function copy can be longer than in the source, and so seem to contain what
// follows it. Of two such nodes, the later one is right.
func syntaxAt(syntax ast.Node, pos token.Pos) []ast.Node {
	if syntax == nil || !pos.IsValid() {
		return nil
	}
	if isMixed(syntax) {
		return mixedAt(syntax, pos)
	}
	var path []ast.Node
	depth := 0
	ast.Inspect(syntax, func(n ast.Node) bool {
		if n == nil {
			depth--
			return false
		}
		if pos < n.Pos() || pos >= n.End() {
			return false
		}
		path = append(path[:depth], n)
		depth++
		return true
	})
	return path
}

// sequenced reports whether Go orders a read against the call at pos: they are
// in different statements or on two sides of && or ||, or the read is part of
// the call's own operands.
func sequenced(read, call []ast.Node, pos token.Pos) bool {
	if len(read) == 0 || len(call) == 0 || statementOf(read) == nil || statementOf(call) == nil {
		return false
	}
	if statementOf(read) != statementOf(call) {
		return true
	}
	n := 0
	for n < min(len(read), len(call)) && read[n] == call[n] {
		n++
	}
	switch shared := call[n-1].(type) {
	case *ast.CallExpr:
		return shared.Lparen == pos
	case *ast.SelectorExpr:
		// In c.set(1).n the call gives the address to read from.
		return n < len(read) && read[n] == shared.Sel
	case *ast.BinaryExpr:
		return (shared.Op == token.LAND || shared.Op == token.LOR) && n < len(read) && n < len(call)
	}
	return false
}

func statementOf(path []ast.Node) ast.Stmt {
	for _, n := range slices.Backward(path) {
		if s, ok := n.(ast.Stmt); ok {
			return s
		}
	}
	return nil
}

// overlaps reports whether one field path leads to the other.
func overlaps(a, b []int) bool {
	n := min(len(a), len(b))
	return slices.Equal(a[:n], b[:n])
}
