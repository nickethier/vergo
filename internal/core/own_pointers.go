package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Vergo follows a struct in a local variable further than one behind a pointer,
// so a copy uses variables for pointers that lead to a struct of their own:
//
//	q := &Queue{runs: runs}
//
// becomes a variable with the struct, and &variable stands for q.
//
// A rule can get such a pointer as well:
//
//	func RulePrune(q *Queue, now time.Time) bool {
//		if q == nil {
//			return true
//		}
//		q.Prune(now)
//
// Nobody looks at what q points to when the rule is done, so the copy of a rule
// can work on a copy of the struct. It is made after the test for nil. This is
// only right if no other input can lead to a part of the same struct.

// ownPointer returns the variable that s defines as a pointer to a new struct,
// and the struct. It returns nil if the variable can point to another one later.
func (src *packageSource) ownPointer(decl ast.Node, s ast.Stmt) (*types.Var, ast.Expr) {
	x, ok := s.(*ast.AssignStmt)
	if !ok || x.Tok != token.DEFINE || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		return nil, nil
	}
	id, ok := x.Lhs[0].(*ast.Ident)
	if !ok {
		return nil, nil
	}
	v, _ := src.info.Defs[id].(*types.Var)
	e, address := partAddress(x.Rhs[0])
	if v == nil || !address {
		return nil, nil
	}
	lit, ok := ast.Unparen(e).(*ast.CompositeLit)
	if !ok || !src.fixedPointer(decl, v) {
		return nil, nil
	}
	return v, lit
}

// madePointer is ownPointer for a call of a function that returns a new struct:
//
//	q := NewQueue()
//
// Nothing else has the pointer, so a copy of what it leads to is as good. If the
// function can also return nil, the next statement has to follow the pointer. The
// copy then panics a little earlier than Go, which only code that recovers can
// tell, so there may be none in moreCopies.nils.
func (t *sourceTable) madePointer(src *packageSource, decl ast.Node, s ast.Stmt, nils bool) (*types.Var, *ast.CallExpr) {
	x, ok := s.(*ast.AssignStmt)
	if !ok || x.Tok != token.DEFINE || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		return nil, nil
	}
	id, ok := x.Lhs[0].(*ast.Ident)
	if !ok {
		return nil, nil
	}
	v, _ := src.info.Defs[id].(*types.Var)
	c, ok := ast.Unparen(x.Rhs[0]).(*ast.CallExpr)
	if !ok || v == nil || !src.fixedPointer(decl, v) {
		return nil, nil
	}
	made, orNil := t.returnsLiteral(staticFunction(src.info, ast.Unparen(c.Fun)))
	if !made || orNil && !(nils && surelyFollows(src.info, nextStatement(decl, s), v)) {
		return nil, nil
	}
	return v, c
}

// returnsLiteral reports whether every return statement of f, which has no other
// result, gives the address of a composite literal, or nil.
func (t *sourceTable) returnsLiteral(f *types.Func) (made, orNil bool) {
	if f == nil || f.Signature().Results().Len() != 1 || !isPointerType(f.Signature().Results().At(0).Type()) || len(typeParameters(f)) != 0 {
		return false, false
	}
	src, decl := t.declaration(f)
	if decl == nil || decl.Body == nil {
		return false, false
	}
	other := false
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.DeferStmt:
			other = true // It can recover, or change the result.
		case *ast.ReturnStmt:
			if len(x.Results) != 1 {
				other = true
				return false
			}
			if src.info.Types[x.Results[0]].IsNil() {
				orNil = true
				return false
			}
			e, address := partAddress(x.Results[0])
			if !address {
				other = true
				return false
			}
			_, lit := ast.Unparen(e).(*ast.CompositeLit)
			made, other = true, other || !lit
		}
		return true
	})
	return made && !other, orNil
}

// nextStatement returns the statement after s in the same block, or nil.
func nextStatement(decl ast.Node, s ast.Stmt) ast.Stmt {
	var next ast.Stmt
	ast.Inspect(decl, func(n ast.Node) bool {
		var list []ast.Stmt
		switch x := n.(type) {
		case *ast.BlockStmt:
			list = x.List
		case *ast.CaseClause:
			list = x.Body
		case *ast.CommClause:
			list = x.Body
		}
		if i := slices.Index(list, s); i >= 0 && i+1 < len(list) {
			next = list[i+1]
		}
		return next == nil
	})
	return next
}

// surelyFollows reports whether s panics, or does not end, if the pointer v is nil.
func surelyFollows(info *types.Info, s ast.Stmt, v *types.Var) bool {
	switch x := s.(type) {
	case *ast.IfStmt:
		if x.Init != nil && follow(info, x.Init, v) || follow(info, x.Cond, v) {
			return true
		}
		block, _ := x.Else.(*ast.BlockStmt)
		if block == nil || len(block.List) == 0 || len(x.Body.List) == 0 {
			return false
		}
		return surelyFollows(info, x.Body.List[0], v) && surelyFollows(info, block.List[0], v)
	case *ast.AssignStmt, *ast.ExprStmt, *ast.IncDecStmt, *ast.ReturnStmt:
		return follow(info, x, v)
	}
	return false
}

// follow reports whether n always reads or writes a field of the struct behind v.
func follow(info *types.Info, n ast.Node, v *types.Var) bool {
	names := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && info.Uses[id] == v
	}
	found := false
	ast.Inspect(n, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				found = found || follow(info, x.X, v)
				return false // Go may not run the right side.
			}
		case *ast.CallExpr:
			if builtinName(info, x) == "len" || builtinName(info, x) == "cap" {
				return false // It can be a constant, for the length of an array.
			}
		case *ast.SelectorExpr:
			sel := info.Selections[x]
			found = found || sel != nil && sel.Kind() == types.FieldVal && names(x.X)
		case *ast.StarExpr:
			found = found || names(x.X)
		}
		return !found
	})
	return found
}

// recovers reports whether f, or code that it can call, has a defer statement or
// calls something that Vergo does not find in the source.
func (t *sourceTable) recovers(f *types.Func, seen map[*types.Func]bool) bool {
	if f = f.Origin(); seen[f] {
		return false
	}
	seen[f] = true
	src, decl := t.declaration(f)
	if decl == nil || decl.Body == nil {
		return false
	}
	found := defers(decl.Body)
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && !found {
			if g, ok := src.info.Uses[id].(*types.Func); ok {
				r := g.Signature().Recv()
				found = r != nil && types.IsInterface(r.Type()) || sameModule(f.Pkg(), g.Pkg()) && t.recovers(g, seen)
			}
		}
		return !found
	})
	return found
}

// fixedPointer reports whether v is a pointer to a declared struct that never
// changes, so that every use of it means the same struct.
func (src *packageSource) fixedPointer(decl ast.Node, v *types.Var) bool {
	uses := src.variableUses(decl)
	return isPointerType(v.Type()) && ownerType(v.Type()) != nil && !modeledElsewhere(ownerType(v.Type())) && uses.assigned[v] == 1 && !uses.shared[v]
}

// ownPointers finds the variables that s defines and the parameters that s is the
// first to use.
func (u *copyUnit) ownPointers(s ast.Stmt) ([]ast.Stmt, bool) {
	if !u.c.more.flat {
		return nil, false
	}
	if out, ok := u.aliases(s); ok {
		return out, true
	}
	for _, in := range u.inputs {
		if in.at != s || u.pointees[in.pointer] != nil {
			continue
		}
		start := func(pos token.Pos) ast.Stmt {
			from := u.c.star(u.c.use(u.variable(in.pointer), pos), derefType(in.pointer.Type()), pos)
			return u.ownStruct(in.pointer, from, pos)
		}
		if !in.after {
			first := start(s.Pos())
			return append([]ast.Stmt{first}, u.stmt(s)...), true
		}
		u.inputs = slices.DeleteFunc(slices.Clone(u.inputs), func(o ownInput) bool { return o == in })
		out := u.stmt(s)
		return append(out, start(s.End())), true
	}
	if x, ok := s.(*ast.AssignStmt); ok && x.Tok == token.DEFINE && len(x.Lhs) == 1 && len(x.Rhs) == 1 {
		// Another name for the same struct.
		if from, ok := ast.Unparen(x.Rhs[0]).(*ast.Ident); ok && u.pointees[u.src.info.Uses[from]] != nil {
			if v, ok := u.src.info.Defs[x.Lhs[0].(*ast.Ident)].(*types.Var); ok && u.src.fixedPointer(u.decl, v) && u.states[v].state == nil && u.revealed[v] == nil {
				u.pointees[v] = u.pointees[u.src.info.Uses[from]]
				return nil, true
			}
		}
	}
	if v, lit := u.src.ownPointer(u.decl, s); v != nil && u.states[v].state == nil && u.revealed[v] == nil {
		return []ast.Stmt{u.ownStruct(v, u.expr(lit), s.Pos())}, true
	}
	if v, c := u.c.table.madePointer(u.src, u.decl, s, u.c.more.nils); v != nil && u.states[v].state == nil && u.revealed[v] == nil {
		from := u.c.star(u.expr(c), derefType(u.typ(v.Type(), s.Pos())), s.Pos())
		return []ast.Stmt{u.ownStruct(v, from, s.Pos())}, true
	}
	return nil, false
}

// ownStruct declares a variable for the struct behind the pointer v, which starts
// as from, and uses its address for v from here on.
func (u *copyUnit) ownStruct(v *types.Var, from ast.Expr, pos token.Pos) ast.Stmt {
	own := types.NewVar(pos, u.pkg.pkg, v.Name(), derefType(u.typ(v.Type(), pos)))
	u.owned[own], u.pointees[v] = true, own
	return &ast.AssignStmt{Lhs: []ast.Expr{u.c.definition(own)}, TokPos: pos, Tok: token.DEFINE, Rhs: []ast.Expr{from}}
}

// ownInput is a pointer that a rule gets, and the statement of the rule that
// uses it first. After says that this is the test for nil, so that the copy of
// the struct comes after it.
type ownInput struct {
	pointer *types.Var
	at      ast.Stmt
	after   bool
}

// ownInputs finds the pointers whose structs the copy of a rule can copy.
func (src *packageSource) ownInputs(decl *ast.FuncDecl) []ownInput {
	if decl.Recv != nil {
		return nil
	}
	info := src.info
	params := info.Defs[decl.Name].(*types.Func).Signature().Params()
	var out []ownInput
	for i := range params.Len() {
		v := params.At(i)
		if !src.fixedPointer(decl, v) || !src.alone(params, i) {
			continue
		}
		mentions := func(n ast.Node) bool {
			found := false
			ast.Inspect(n, func(n ast.Node) bool {
				id, ok := n.(*ast.Ident)
				found = found || ok && info.Uses[id] == v
				return !found
			})
			return found
		}
		first := slices.IndexFunc(decl.Body.List, func(s ast.Stmt) bool { return mentions(s) })
		if first < 0 {
			continue
		}
		in := ownInput{pointer: v, at: decl.Body.List[first]}
		if test, ok := in.at.(*ast.IfStmt); ok && leavesIfNil(info, test, v) {
			in.after = true
		}
		if !in.after && !needsStruct(info, in.at, v) {
			continue
		}
		out = append(out, in)
	}
	return out
}

// leavesIfNil reports whether test is "if v == nil { return … }", also with more
// conditions beside it. The conditions can read *v but not change it.
func leavesIfNil(info *types.Info, test *ast.IfStmt, v *types.Var) bool {
	if test.Init != nil || test.Else != nil || !leaves(test.Body) {
		return false
	}
	calls := false
	ast.Inspect(test.Cond, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		calls = calls || ok && builtinName(info, c) != "len"
		return !calls
	})
	var stops func(e ast.Expr) bool
	stops = func(e ast.Expr) bool {
		x, ok := ast.Unparen(e).(*ast.BinaryExpr)
		return ok && (x.Op == token.LOR && (stops(x.X) || stops(x.Y)) || x.Op == token.EQL && isNilTest(info, x, v))
	}
	_, returns := test.Body.List[len(test.Body.List)-1].(*ast.ReturnStmt)
	return !calls && returns && stops(test.Cond)
}

func isNilTest(info *types.Info, x *ast.BinaryExpr, v *types.Var) bool {
	is := func(a, b ast.Expr) bool {
		id, ok := ast.Unparen(a).(*ast.Ident)
		return ok && info.Uses[id] == v && info.Types[b].IsNil()
	}
	return is(x.X, x.Y) || is(x.Y, x.X)
}

// needsStruct reports whether s always panics if v is nil, because it reads or
// writes a field of the struct.
func needsStruct(info *types.Info, s ast.Stmt, v *types.Var) bool {
	switch s.(type) {
	case *ast.AssignStmt, *ast.IncDecStmt, *ast.ExprStmt, *ast.ReturnStmt:
	default:
		return false
	}
	found := false
	ast.Inspect(s, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.UnaryExpr:
			return x.Op != token.AND // &v.field
		case *ast.BinaryExpr:
			if x.Op == token.LAND || x.Op == token.LOR {
				return false // Go may leave out the right side.
			}
		case *ast.SelectorExpr:
			id, ok := ast.Unparen(x.X).(*ast.Ident)
			sel := info.Selections[x]
			if ok && info.Uses[id] == v && sel != nil && sel.Kind() == types.FieldVal && len(sel.Index()) == 1 {
				if _, array := info.TypeOf(x).Underlying().(*types.Array); !array {
					found = true // len(v.array) reads nothing.
				}
			}
		case *ast.CallExpr:
			// The address of the field can be all that a method needs.
			if m, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok && info.Selections[m] != nil && info.Selections[m].Kind() == types.MethodVal {
				found = found || slices.ContainsFunc(x.Args, func(a ast.Expr) bool { return needsStruct(info, &ast.ExprStmt{X: a}, v) })
				return false
			}
		}
		return !found
	})
	return found
}

// alone reports whether nothing that the parameters lead to can share memory with
// the struct behind the pointer at i, apart from what the struct itself refers to.
func (src *packageSource) alone(params *types.Tuple, i int) bool {
	pointer := params.At(i).Type()
	for j := range params.Len() {
		if j != i && !src.apart(pointer, params.At(j).Type()) {
			return false
		}
	}
	return src.apart(pointer, derefType(pointer))
}

// apart reports whether a value of type t cannot lead to the struct behind a
// pointer of the type pointer, or to a part of it.
func (src *packageSource) apart(pointer, t types.Type) bool {
	owner := derefType(pointer)
	return !reachesType(t, func(t types.Type) bool {
		switch x := t.Underlying().(type) {
		case *types.Pointer:
			return holdsPart(owner, x.Elem()) || holdsPart(x.Elem(), owner)
		case *types.Slice:
			return holdsArray(owner, x.Elem()) || holdsPart(x.Elem(), owner)
		case *types.Interface:
			// Code can get the pointer out of an empty one only by its type.
			return types.Implements(pointer, x) && (x.NumMethods() != 0 || src.asserts(pointer))
		}
		return false
	}, map[types.Type]bool{})
}

// asserts reports whether the package looks for the pointer type t in interfaces.
func (src *packageSource) asserts(t types.Type) bool {
	found := false
	is := func(e ast.Expr) bool {
		got := src.info.TypeOf(e)
		return e != nil && got != nil && types.Identical(got, t)
	}
	for _, file := range src.syntax {
		ast.Inspect(file, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.TypeAssertExpr:
				found = found || is(x.Type)
			case *ast.CaseClause:
				found = found || slices.ContainsFunc(x.List, func(e ast.Expr) bool { return src.info.Types[e].IsType() && is(e) })
			}
			return !found
		})
	}
	return found
}

// holdsPart reports whether a value of type t has one of type part in its own
// memory.
func holdsPart(t, part types.Type) bool {
	if types.IdenticalIgnoreTags(t.Underlying(), part.Underlying()) {
		return true
	}
	switch x := t.Underlying().(type) {
	case *types.Struct:
		for f := range x.Fields() {
			if holdsPart(f.Type(), part) {
				return true
			}
		}
	case *types.Array:
		return holdsPart(x.Elem(), part)
	}
	return false
}

// holdsArray reports whether a value of type t has an array in its own memory
// that a slice with elements of type elem can use.
func holdsArray(t, elem types.Type) bool {
	switch x := t.Underlying().(type) {
	case *types.Struct:
		for f := range x.Fields() {
			if holdsArray(f.Type(), elem) {
				return true
			}
		}
	case *types.Array:
		return holdsPart(x.Elem(), elem) || holdsPart(elem, x.Elem()) || holdsArray(x.Elem(), elem)
	}
	return false
}
