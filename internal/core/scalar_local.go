package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

func (l *lowering) findScalarLocals() error {
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			a, ok := inst.(*ssa.Alloc)
			if !ok {
				continue
			}
			ptr := a.Type().(*types.Pointer)
			// SSA conservatively marks cells passed into calls as heap cells;
			// Direct access and callee receiver checks establish non-escape.
			if l.loops != nil || l.header == nil || b == l.header || !b.Dominates(l.header) || l.typ(ptr.Elem()) != "uint64" || !directAccesses(a, false, func(c *ssa.Call) bool {
				f := c.Call.StaticCallee()
				return f != nil && f.Signature.Recv() != nil && len(c.Call.Args) == 1 && c.Call.Args[0] == a
			}) {
				return l.fail(a, "unsupported scalar local (escapes, aliases, or is allocated inside the loop)")
			}
			l.locals[a] = "uint64"
			l.carried = append(l.carried, a)
			l.p.Slots = append(l.p.Slots, "uint64")
		}
	}
	if len(l.carried) == 0 {
		return nil
	}
	// Preserve checked preheader values as immutable live-ins, so neither
	// renderer re-executes their computations outside the entry's guards.
	states, err := l.liveAfterPhis(l.f.Blocks)
	if err != nil {
		return err
	}
	live := states[l.header]
	for _, b := range l.f.Blocks {
		if b == l.header || !b.Dominates(l.header) {
			continue
		}
		for _, inst := range b.Instrs {
			v, ok := inst.(ssa.Value)
			if !ok || !live[v] || l.locals[v] != "" {
				continue
			}
			t := l.typ(v.Type())
			if !number(t) {
				return l.fail(inst, "unsupported scalar live-in")
			}
			l.carried = append(l.carried, v)
			l.p.Slots = append(l.p.Slots, t)
		}
	}
	return nil
}

func intPointer(t types.Type) bool {
	return types.Identical(t, types.NewPointer(types.Typ[types.Int]))
}

// SSA conservatively marks a local passed to another function as Heap.
// We accept that allocation only after checking every use, and lowering
// each direct borrower under the same restrictions. One pointer parameter
// per callee means a store cannot invalidate another alias of its argument.
func scalarAccesses(addr ssa.Value) bool {
	return directAccesses(addr, false, func(c *ssa.Call) bool {
		if c.Call.StaticCallee() == nil {
			return false
		}
		i := slices.Index(c.Call.Args, addr)
		return i >= 0 && !slices.Contains(c.Call.Args[i+1:], addr)
	})
}

// SSA places scalar loads in a particular order, but Go does not order an
// ordinary read against a call in the same statement. Check the source
// statement, not the SSA block: short-circuit expressions can span blocks,
// while statements that serialize the read and call can share one block.
func ambiguousScalarBorrow(f *ssa.Function, addr ssa.Value) *ssa.Call {
	refs := addr.Referrers()
	if refs == nil || !slices.ContainsFunc(*refs, func(i ssa.Instruction) bool {
		_, load := i.(*ssa.UnOp)
		return load
	}) {
		return nil
	}
	syntax := f.Syntax()
	name, byAddress := addr.Name(), false
	if alloc, ok := addr.(*ssa.Alloc); ok {
		name, byAddress = alloc.Comment, true
	}
	borrows := map[*ast.Ident]bool{}
	statements := map[ast.Stmt]*ssa.Call{}
	var first *ssa.Call
	for _, ref := range *refs {
		c, ok := ref.(*ssa.Call)
		if !ok {
			continue
		}
		stmt, call := enclosingBorrow(syntax, c.Pos())
		i := slices.Index(c.Call.Args, addr)
		if stmt == nil || call == nil || i < 0 || i >= len(call.Args) {
			return c
		}
		id := scalarBorrowIdent(call.Args[i], byAddress)
		if id == nil || id.Name != name {
			return c
		}
		borrows[id] = true
		statements[stmt] = c
		if first == nil {
			first = c
		}
	}
	if first != nil && scalarHasAlias(syntax, name, addr.Pos(), byAddress, borrows) {
		return first
	}
	for stmt, c := range statements {
		if statementReadsScalar(stmt, name, borrows) {
			return c
		}
	}
	return nil
}

func enclosingBorrow(syntax ast.Node, pos token.Pos) (stmt ast.Stmt, call *ast.CallExpr) {
	if syntax == nil || !pos.IsValid() {
		return nil, nil
	}
	ast.Inspect(syntax, func(n ast.Node) bool {
		if n == nil || pos < n.Pos() || pos >= n.End() {
			return false
		}
		if s, ok := n.(ast.Stmt); ok {
			stmt = s
		}
		if c, ok := n.(*ast.CallExpr); ok && c.Lparen == pos {
			call = c
		}
		return true
	})
	return stmt, call
}

func scalarBorrowIdent(expr ast.Expr, byAddress bool) *ast.Ident {
	arg := ast.Unparen(expr)
	if byAddress {
		u, ok := arg.(*ast.UnaryExpr)
		if !ok || u.Op != token.AND {
			return nil
		}
		arg = ast.Unparen(u.X)
	}
	id, _ := arg.(*ast.Ident)
	return id
}

// SSA can erase pointer copies such as alias := &s. Do not rely on a
// source-name check unless the cell is used without such aliases.
func scalarHasAlias(syntax ast.Node, name string, decl token.Pos, byAddress bool, borrows map[*ast.Ident]bool) bool {
	derefs := map[*ast.Ident]bool{}
	alias := false
	ast.Inspect(syntax, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.StarExpr:
			if id, ok := ast.Unparen(n.X).(*ast.Ident); !byAddress && ok {
				derefs[id] = true
			}
		case *ast.UnaryExpr:
			if n.Op != token.AND {
				break
			}
			if byAddress {
				if id := scalarBorrowIdent(n, true); id != nil && id.Name == name && !borrows[id] {
					alias = true
				}
			} else if star, ok := ast.Unparen(n.X).(*ast.StarExpr); ok {
				if id, ok := ast.Unparen(star.X).(*ast.Ident); ok && id.Name == name {
					alias = true
				}
			}
		case *ast.Ident:
			alias = alias || !byAddress && n.Name == name && n.Pos() != decl && !borrows[n] && !derefs[n]
		}
		return !alias
	})
	return alias
}

func statementReadsScalar(stmt ast.Stmt, name string, borrows map[*ast.Ident]bool) bool {
	read := false
	ast.Inspect(stmt, func(n ast.Node) bool {
		if nested, ok := n.(ast.Stmt); ok && nested != stmt {
			return false // A separate statement is sequenced by Go.
		}
		if id, ok := n.(*ast.Ident); ok && id.Name == name && !borrows[id] {
			read = true
		}
		return !read
	})
	return read
}

func callResult(call *Expr, typ string, index int) *Expr {
	if call.Type != "tuple" {
		return call
	}
	return &Expr{Op: "extract", Type: typ, ID: index, Args: []*Expr{call}}
}

func (l *lowering) scalarStorage(env bindings, inst ssa.Instruction) (bool, error) {
	switch v := inst.(type) {
	case *ssa.Alloc:
		t := l.locals[v]
		if t == "" && l.header == nil && l.loops == nil && !l.p.Writable && intPointer(v.Type()) && scalarAccesses(v) {
			if c := ambiguousScalarBorrow(l.f, v); c != nil {
				return false, l.fail(c, "ambiguous scalar read and borrow")
			}
			t = "int"
			l.locals[v] = t
		}
		if t != "" {
			env[v] = &Expr{Op: "const", Type: t, Value: "0"}
			return true, nil
		}
	case *ssa.Store:
		if t := l.locals[v.Addr]; t != "" && env[v.Addr] != nil {
			if x := l.value(env, v.Val); x != nil && x.Type == t {
				env[v.Addr] = x
				return true, nil
			}
		}
	case *ssa.UnOp:
		if v.Op == token.MUL && l.locals[v.X] != "" && env[v.X] != nil {
			env[v] = env[v.X]
			return true, nil
		}
	}
	return false, nil
}
