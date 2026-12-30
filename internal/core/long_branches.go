package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"math"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A model repeats the rest of a block after each way through a branch. With
// eight of these in a row, that is 256 times:
//
//	if b&0x80 != 0 {
//		types = append(types, base)
//	}
//	if b&0x40 != 0 {
//		types = append(types, base+1)
//	}
//	…
//
// If the model of a function is too large, a copy has what comes after such a
// branch in a function of its own. It gets the variables that the code reads and
// returns those that it assigns, see outlined_code.go:
//
//	if b&0x80 != 0 {
//		types = append(types, base)
//	}
//	types = part_1(b, types, base)
//
// Both ways through the branch then go on with one short call, and the model
// grows with the number of branches.

// maxOpenBranches is how many branches in a row a block keeps.
const maxOpenBranches = 3

// withSmallSteps tries f again with such a copy, if err says that a model is too
// large.
func (g *graph) withSmallSteps(f *ssa.Function, err error, args []types.Type) (*Program, error) {
	obj, ok := f.Object().(*types.Func)
	if !ok || g.small || g.pointers || g.values || g.copied || g.errors.sources == nil || !tooLargeModel(err) || !g.errors.sources.reason(obj).branches {
		return nil, err
	}
	h := g.fresh()
	h.rule, h.owned, h.lists, h.small = g.rule, g.owned, g.lists, true
	if p, other := h.known(f, args...); other == nil {
		p.setSmallSteps()
		return p, nil
	}
	return nil, err
}

func (p *Program) setSmallSteps() {
	p.SmallSteps = true
	for _, q := range p.Callees {
		q.setSmallSteps()
	}
}

// tooLargeModel reports whether err can come from the size of a model.
func tooLargeModel(err error) bool {
	for _, part := range []string{"too large for Lean", "excessive", "expanded size limit", "slice literal that is too long"} {
		if strings.Contains(err.Error(), part) {
			return true
		}
	}
	return false
}

// branchesOn reports whether code can go on after s in more than one way.
func branchesOn(s ast.Stmt) bool { return waysOn(s) > 1 }

// waysOn counts the ways through s that reach the next statement, up to two. A
// loop is one, because all of them meet at its end.
func waysOn(s ast.Stmt) int {
	switch x := s.(type) {
	case *ast.ReturnStmt, *ast.BranchStmt:
		return 0
	case *ast.BlockStmt:
		return waysThrough(x.List)
	case *ast.LabeledStmt:
		return waysOn(x.Stmt)
	case *ast.IfStmt:
		other := 1
		if x.Else != nil {
			other = waysOn(x.Else)
		}
		return min(waysThrough(x.Body.List)+other, 2)
	case *ast.SwitchStmt:
		return waysToChoose(x.Body)
	case *ast.TypeSwitchStmt:
		return waysToChoose(x.Body)
	}
	return 1
}

func waysToChoose(body *ast.BlockStmt) int {
	n, all := 0, false
	for _, s := range body.List {
		c := s.(*ast.CaseClause)
		all = all || c.List == nil
		n += waysThrough(c.Body)
	}
	if !all {
		n++
	}
	return min(n, 2)
}

func waysThrough(list []ast.Stmt) int {
	n := 1
	for _, s := range list {
		n = min(n*waysOn(s), 2)
	}
	return n
}

// longBranches reports whether a block in the declaration has more branches in a
// row than maxOpenBranches.
func longBranches(decl *ast.FuncDecl) bool {
	found := false
	ast.Inspect(decl, func(n ast.Node) bool {
		var list []ast.Stmt
		switch x := n.(type) {
		case *ast.BlockStmt:
			list = x.List
		case *ast.CaseClause:
			list = x.Body
		}
		count := 0
		for _, s := range list {
			if branchesOn(s) {
				count++
			}
		}
		found = found || count > maxOpenBranches
		return !found
	})
	return found
}

// smallSteps moves the code after the branches in a block of the copy to
// functions of their own.
func (u *copyUnit) smallSteps(list []ast.Stmt) []ast.Stmt {
	count := 0
	for _, s := range list {
		if branchesOn(s) {
			count++
		}
	}
	if !u.c.small || count <= maxOpenBranches {
		return list
	}
	var rest []ast.Stmt
	open := false // The rest has a branch.
	for i := len(list) - 1; i >= 0; i-- {
		s := list[i]
		if branchesOn(s) {
			if open {
				rest = u.outlineStmts(rest, spanOf(rest), math.MaxInt)
			}
			open = true
		}
		rest = append([]ast.Stmt{s}, rest...)
	}
	return rest
}

// spanOf is a node with the place of the list in the source.
func spanOf(list []ast.Stmt) ast.Node {
	first, last := token.NoPos, token.NoPos
	for _, s := range list {
		if p := s.Pos(); p.IsValid() && !first.IsValid() {
			first = p
		}
		if p := s.End(); p.IsValid() && p > last {
			last = p
		}
	}
	return &ast.BadStmt{From: first, To: last}
}
