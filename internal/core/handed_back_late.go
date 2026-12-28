package core

import (
	"go/ast"
	"go/types"
)

// A call such as io.ReadFull(r, buf) writes to buf in two ways, one with an error
// and one without. Most code tests the error at once:
//
//	if _, err := io.ReadFull(r, buf); err != nil {
//		return err
//	}
//
// The new code then writes to buf in the branch of the error and after it. This
// saves a test of the same error, which would double the paths of the model with
// each call.
type lateWrites struct {
	call            *ast.CallExpr // the call, and what follows if it returns an error
	failed          *ast.BlockStmt
	onError, onDone string // the lines for each way
	written         bool
}

// awaitTest looks for the test of an error right after the call of s.
func (u *handedUnit) awaitTest(s, next ast.Stmt) {
	x, ok := s.(*ast.AssignStmt)
	test, ok2 := next.(*ast.IfStmt)
	if !ok || !ok2 || len(x.Rhs) != 1 || test.Else != nil || len(test.Body.List) == 0 || !leavesBlock(test.Body.List[len(test.Body.List)-1]) {
		return
	}
	call, ok := ast.Unparen(x.Rhs[0]).(*ast.CallExpr)
	if !ok {
		return
	}
	for i, e := range x.Lhs {
		id, ok := e.(*ast.Ident)
		if !ok {
			return
		}
		o := u.src.info.ObjectOf(id)
		if i == len(x.Lhs)-1 {
			if o == nil || !isError(o.Type()) || errorTest(u.src.info, test.Cond, false) != o {
				return
			}
		} else if id.Name != "_" && u.src.info.Defs[id] == nil {
			return // A new value can change what the lines below mean.
		}
	}
	if u.late != nil && u.late.written {
		u.fail(x.Pos(), "call that changes an argument before the test of its error")
	}
	u.late = &lateWrites{call: call, failed: test.Body}
}

// write writes what the call x does to base with and without an error.
func (u *handedUnit) write(x *ast.CallExpr, base *handedSlot, err, onError, onDone string) {
	if l := u.late; l != nil && l.call == x {
		l.onError, l.onDone, l.written = onError, onDone, true
		if u.unused(base, l.failed) {
			l.onError = ""
		}
		return
	}
	if onError == "" {
		u.line("if %s == nil {\n%s}", err, onDone)
		return
	}
	u.line("if %s != nil {\n%s} else {\n%s}", err, onError, onDone)
}

// unused reports whether nothing reads a variable after the start of a block that
// ends the function.
func (u *handedUnit) unused(s *handedSlot, b *ast.BlockStmt) bool {
	root := s.root()
	if root.param >= 0 {
		return false
	}
	for _, p := range u.params {
		if p.root() == root {
			return false
		}
	}
	if _, ok := b.List[len(b.List)-1].(*ast.ReturnStmt); !ok {
		return false
	}
	unused := true
	ast.Inspect(b, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.BranchStmt:
			unused = false
		case *ast.ReturnStmt:
			unused = unused && (len(x.Results) != 0 || u.decl.Type.Results == nil)
		case *ast.Ident:
			o := u.src.info.Uses[x]
			if v, ok := o.(*types.Var); ok && !v.IsField() {
				// A variable without a slot is declared later or in a package.
				t := u.slots[o]
				unused = unused && (t == nil || t.root() != root && len(t.views) == 0)
			}
		}
		return unused
	})
	return unused
}

// takeLate returns the lines that wait for the test x of an error.
func (u *handedUnit) takeLate(x *ast.IfStmt) (onError, onDone string) {
	l := u.late
	if l == nil || !l.written || l.failed != x.Body {
		return "", ""
	}
	u.late = nil
	return l.onError, l.onDone
}
