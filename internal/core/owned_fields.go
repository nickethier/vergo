package core

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"reflect"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// A parser often keeps a pointer that nothing else has:
//
//	type Parser struct{ in io.ByteReader }
//
//	func Parse(data []byte) (byte, error) {
//		p := &Parser{in: bytes.NewReader(data)}
//		return p.in.ReadByte()
//	}
//
// The model has no pointers that a function can write through and that a struct
// keeps. But here a struct inside the parser does the same as the pointer:
//
//	type Parser struct{ in bytes.Reader }
//	... p := &Parser{in: *bytes.NewReader(data)}
//
// So for a function that has no other model, this file writes its package again
// with such a field, for the functions that it calls. The type checker checks the
// result, and ownedFields that both programs do the same:
//
//   - Every composite literal of the parser puts a pointer in the field that no
//     variable keeps, always to the same type. Nothing else sets the field.
//   - Nothing copies a parser, makes one without a literal or gets one from
//     outside. So its address, and that of its field, always mean the same one.
//
// Then p.in in the original is &p.in in the new program.

// ownedRoot tries a copy of the package of f in which structs hold what only
// they point to. It returns nil if there is nothing to change.
func (g *graph) ownedRoot(f *ssa.Function) (*Program, error) {
	obj, ok := f.Object().(*types.Func)
	table := g.errors.sources
	if !ok || table == nil || g.owned || g.unknown != nil || g.linked || f.Parent() != nil || f.Synthetic != "" || len(typeParameters(obj)) != 0 {
		return nil, nil
	}
	o := &ownedFields{table: table, root: obj, held: map[*types.Var]types.Type{}, edits: map[ast.Node]func(ast.Node) ast.Node{}}
	if !o.find() {
		return nil, nil
	}
	sizes := types.SizesFor("gc", map[int]string{32: "386", 64: "amd64"}[g.bits])
	fn, made := o.rewrite(f.Prog, sizes)
	for _, p := range made {
		src := table.packages[p]
		g.errors.code.own.copies = append(g.errors.code.own.copies, func() { g.errors.releaseCopy(f.Prog, p, src) })
	}
	defer func() {
		for _, p := range made {
			delete(table.packages, p)
		}
	}()
	if fn == nil {
		return nil, nil
	}
	h := g.fresh()
	h.rule, h.owned = g.rule, true
	return h.known(fn)
}

// releaseCopy drops a package that ownedRoot made, like copier.release, and what
// is known about it.
func (e *errorSources) releaseCopy(prog *ssa.Program, p *types.Package, src *packageSource) {
	for _, obj := range src.info.Defs {
		if f, ok := obj.(*types.Func); ok {
			delete(e.sources.mentions, f)
			delete(e.sources.uses, f)
		}
	}
	dropBodies(prog, src.info, src.syntax)
	if made := prog.Package(p); made != nil {
		delete(e.variables, made)
		for _, m := range made.Members {
			if v, ok := m.(*ssa.Global); ok {
				delete(e.tables, v)
			}
		}
		if start := made.Func("init"); start != nil {
			for inst := range instructions(start) {
				delete(e.order, inst)
			}
			dropBody(start)
		}
	}
	*src.info = types.Info{}
}

// ownedFields looks for owned fields in the functions that one root calls.
type ownedFields struct {
	table *sourceTable
	root  *types.Func
	reach []reached
	held  map[*types.Var]types.Type // by field, the pointer that it always holds
	edits map[ast.Node]func(ast.Node) ast.Node
	named []typeName
}

type reached struct {
	fn   *types.Func
	src  *packageSource
	decl *ast.FuncDecl
}

// maxReached bounds how many functions the search for owned fields looks at.
const maxReached = 256

// calls returns the functions of the module that decl mentions, and whether it
// has a literal that puts a pointer in a field.
func (t *sourceTable) calls(f *types.Func) mentioned {
	if known, ok := t.mentions[f]; ok {
		return known
	}
	var out mentioned
	src, decl := t.declaration(f)
	if decl != nil {
		seen := map[*types.Func]bool{}
		ast.Inspect(decl.Body, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.Ident:
				if g, ok := src.info.Uses[x].(*types.Func); ok && sameModule(f.Pkg(), g.Pkg()) && !seen[g.Origin()] {
					seen[g.Origin()] = true
					out.calls = append(out.calls, g.Origin())
				}
			case *ast.CompositeLit:
				eachField(src.info, x, func(field *types.Var, _ ast.Expr) {
					out.literal = out.literal || canOwn(field)
				})
			}
			return true
		})
	}
	if t.mentions == nil {
		t.mentions = map[*types.Func]mentioned{}
	}
	t.mentions[f] = out
	return out
}

type mentioned struct {
	calls   []*types.Func
	literal bool
}

// canOwn reports whether a field can hold a pointer to a struct that changes.
func canOwn(f *types.Var) bool {
	if f.Embedded() || types.IsInterface(f.Type()) && !hidesPointer(f.Type()) {
		return false
	}
	return types.IsInterface(f.Type()) || pointedStruct(f.Type()) != nil
}

// pointedStruct returns the declared struct type that t points to, or nil.
func pointedStruct(t types.Type) *types.Named {
	if t == nil || structPointer(t) == nil {
		return nil
	}
	named := ownerType(t)
	if named == nil || modeledElsewhere(named) || named.TypeArgs().Len() != 0 {
		return nil
	}
	return named
}

// eachField calls visit for each field that the literal x sets.
func eachField(info *types.Info, x *ast.CompositeLit, visit func(*types.Var, ast.Expr)) {
	t := info.TypeOf(x)
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		t = ptr.Elem()
	}
	s, ok := t.Underlying().(*types.Struct)
	if !ok {
		return
	}
	for i, e := range x.Elts {
		if kv, ok := e.(*ast.KeyValueExpr); ok {
			if f, ok := info.Uses[kv.Key.(*ast.Ident)].(*types.Var); ok {
				visit(f, kv.Value)
			}
		} else if i < s.NumFields() {
			visit(s.Field(i), e)
		}
	}
}

func (o *ownedFields) find() bool {
	seen := map[*types.Func]bool{}
	var visit func(*types.Func)
	literal := false
	visit = func(f *types.Func) {
		if seen[f] || len(seen) > maxReached {
			return
		}
		seen[f] = true
		src, decl := o.table.declaration(f)
		if decl == nil {
			return
		}
		m := o.table.calls(f)
		literal = literal || m.literal
		o.reach = append(o.reach, reached{f, src, decl})
		for _, g := range m.calls {
			visit(g)
		}
	}
	visit(o.root)
	if !literal || len(seen) > maxReached {
		return false
	}
	fields := map[*types.Var]*types.Named{}
	for _, r := range o.reach {
		ast.Inspect(r.decl.Body, func(n ast.Node) bool {
			x, ok := n.(*ast.CompositeLit)
			if !ok {
				return true
			}
			owner, ok := types.Unalias(r.src.info.TypeOf(x)).(*types.Named)
			if !ok || owner.TypeArgs().Len() != 0 || !sameModule(o.root.Pkg(), owner.Obj().Pkg()) || owner.Obj().Parent() != owner.Obj().Pkg().Scope() {
				return true
			}
			eachField(r.src.info, x, func(f *types.Var, _ ast.Expr) {
				if canOwn(f) {
					fields[f] = owner
				}
			})
			return true
		})
	}
	for _, f := range slices.SortedFunc(maps.Keys(fields), func(a, b *types.Var) int { return int(a.Pos() - b.Pos()) }) {
		try := &ownedField{ownedFields: o, field: f, owner: fields[f], edits: map[ast.Node]func(ast.Node) ast.Node{}}
		if try.accept() {
			o.held[f] = try.held
			maps.Copy(o.edits, try.edits)
		}
	}
	return len(o.held) != 0
}

// ownedField checks one field.
type ownedField struct {
	*ownedFields
	field *types.Var
	owner *types.Named
	held  types.Type // set by the first literal
	edits map[ast.Node]func(ast.Node) ast.Node
}

func (o *ownedField) accept() bool {
	if leadsToType(o.root.Signature(), o.owner) {
		return false
	}
	if recv := o.root.Signature().Recv(); recv != nil && leadsToType(recv.Type(), o.owner) {
		return false
	}
	for _, r := range o.reach {
		if !o.scan(r) {
			return false
		}
	}
	return o.held != nil && o.declare()
}

// scan looks at every expression of one function.
func (o *ownedField) scan(r reached) bool {
	info := r.src.info
	ok := true
	if recv := r.fn.Signature().Recv(); recv != nil && containsType(recv.Type(), o.owner) {
		return false // A call copies the struct.
	}
	for _, t := range append(tupleTypes(r.fn.Signature().Params()), tupleTypes(r.fn.Signature().Results())...) {
		ok = ok && !containsType(t, o.owner)
	}
	inspectParents(r.decl.Body, func(n ast.Node, parents []ast.Node) {
		if !ok {
			return
		}
		// Parentheses change nothing.
		at := len(parents) - 1
		for at > 0 {
			if _, paren := parents[at].(*ast.ParenExpr); !paren {
				break
			}
			at--
		}
		parent := parents[at]
		if id, isIdent := n.(*ast.Ident); isIdent {
			for t := range info.Instances[id].TypeArgs.Types() {
				ok = ok && !containsType(t, o.owner)
			}
			if v, isVar := info.Defs[id].(*types.Var); isVar && containsType(v.Type(), o.owner) {
				ok = ok && types.Identical(v.Type(), o.owner) && isDefinition(parent)
			}
		}
		e, isExpr := n.(ast.Expr)
		if !isExpr {
			return
		}
		if _, paren := e.(*ast.ParenExpr); paren {
			return
		}
		tv, known := info.Types[e]
		if known && tv.Type != nil {
			if containsType(tv.Type, o.owner) && !(types.Identical(tv.Type, o.owner) && o.stays(info, e, tv, parent)) {
				ok = false
			}
			if ptr, isPtr := types.Unalias(tv.Type).(*types.Pointer); isPtr && types.Identical(ptr.Elem(), o.owner) {
				if x, call := e.(*ast.CallExpr); call && info.Types[x.Fun].IsType() {
					ok = false
				}
			}
		}
		switch x := e.(type) {
		case *ast.TypeAssertExpr:
			// The struct could come from outside.
			ok = ok && (x.Type == nil || !leadsToType(info.TypeOf(x.Type), o.owner))
		case *ast.CompositeLit:
			ok = ok && o.literal(r, x)
		case *ast.SelectorExpr:
			if sel := info.Selections[x]; sel != nil && sel.Kind() == types.FieldVal && sel.Obj() == o.field {
				ok = ok && o.use(info, x, parent)
			}
		}
		if clause, isCase := parent.(*ast.CaseClause); isCase && tv.IsType() && slices.Contains(clause.List, e) && leadsToType(tv.Type, o.owner) {
			ok = false
		}
	})
	return ok
}

// isDefinition reports whether n gives each variable that it declares a value.
func isDefinition(n ast.Node) bool {
	switch x := n.(type) {
	case *ast.AssignStmt:
		return len(x.Lhs) == len(x.Rhs)
	case *ast.ValueSpec:
		return len(x.Names) == len(x.Values)
	}
	return false
}

// stays reports whether e, which has the type of the owner or names it, neither
// copies an owner nor makes one with an empty field.
func (o *ownedField) stays(info *types.Info, e ast.Expr, tv types.TypeAndValue, parent ast.Node) bool {
	if tv.IsType() {
		switch p := parent.(type) {
		case *ast.CompositeLit, *ast.StarExpr:
			return true
		case *ast.ValueSpec:
			return len(p.Values) == len(p.Names)
		}
		_, name := parent.(*ast.SelectorExpr) // the type of another package
		return name
	}
	if a, ok := parent.(*ast.UnaryExpr); ok {
		return a.Op == token.AND
	}
	if _, made := e.(*ast.CompositeLit); made {
		assign, ok := parent.(*ast.AssignStmt)
		return ok && assign.Tok == token.DEFINE || isSpec(parent)
	}
	switch p := parent.(type) {
	case *ast.AssignStmt:
		id, ok := e.(*ast.Ident)
		return ok && p.Tok == token.DEFINE && info.Defs[id] != nil
	case *ast.ValueSpec:
		id, ok := e.(*ast.Ident)
		return ok && info.Defs[id] != nil
	case *ast.SelectorExpr:
		sel := info.Selections[p]
		if sel == nil {
			return false
		}
		if sel.Kind() == types.MethodVal && len(sel.Index()) == 1 {
			return isPointerType(sel.Obj().(*types.Func).Signature().Recv().Type())
		}
		return true
	}
	return false
}

func isSpec(n ast.Node) bool { _, ok := n.(*ast.ValueSpec); return ok }

// literal checks what a composite literal puts in the field.
func (o *ownedField) literal(r reached, x *ast.CompositeLit) bool {
	t := r.src.info.TypeOf(x)
	s, ok := t.Underlying().(*types.Struct)
	if !ok {
		return !leadsToOwner(t, o.owner)
	}
	has := false
	for f := range s.Fields() {
		has = has || f == o.field
	}
	if !has {
		return true
	}
	if !types.Identical(t, o.owner) {
		return false
	}
	var value ast.Expr
	eachField(r.src.info, x, func(f *types.Var, e ast.Expr) {
		if f == o.field {
			value = e
		}
	})
	if value == nil || !o.fresh(r, value, 0) {
		return false
	}
	o.take(r, value)
	return true
}

// take replaces a pointer that fresh accepted by the struct. A parameter has the
// struct already, because its callers do the same.
func (o *ownedField) take(r reached, e ast.Expr) {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		if v, ok := r.src.info.Uses[id].(*types.Var); ok && parameterOf(r.fn, v) >= 0 {
			return
		}
	}
	o.edits[e] = func(n ast.Node) ast.Node { return &ast.StarExpr{Star: e.Pos(), X: n.(ast.Expr)} }
}

// leadsToOwner is for a literal of a pointer type, such as []*Parser{{...}}.
func leadsToOwner(t types.Type, owner *types.Named) bool {
	ptr, ok := t.Underlying().(*types.Pointer)
	return ok && containsType(ptr.Elem(), owner)
}

// use checks a read of the field.
func (o *ownedField) use(info *types.Info, x *ast.SelectorExpr, parent ast.Node) bool {
	address := func(n ast.Node) ast.Node { return &ast.UnaryExpr{OpPos: x.Pos(), Op: token.AND, X: n.(ast.Expr)} }
	switch p := parent.(type) {
	case *ast.SelectorExpr:
		return true // Go takes the address for a method.
	case *ast.UnaryExpr:
		return false
	case *ast.IncDecStmt, *ast.RangeStmt:
		return false
	case *ast.AssignStmt:
		if slices.ContainsFunc(p.Lhs, func(e ast.Expr) bool { return ast.Unparen(e) == x }) {
			return false
		}
	case *ast.TypeAssertExpr:
		if types.IsInterface(o.field.Type()) {
			t := o.fieldType()
			if t == nil {
				return false
			}
			o.edits[x] = func(n ast.Node) ast.Node {
				return &ast.CallExpr{Fun: &ast.ParenExpr{X: cloneNode(t, nil).(ast.Expr)}, Lparen: x.Pos(), Args: []ast.Expr{address(n).(ast.Expr)}, Rparen: x.End()}
			}
			return true
		}
	}
	o.edits[x] = address
	return true
}

// fresh reports whether e is a pointer to a new struct that nothing else keeps.
func (o *ownedField) fresh(r reached, e ast.Expr, depth int) bool {
	if depth > 8 {
		return false
	}
	info := r.src.info
	is := func(t types.Type) bool {
		if t == nil || pointedStruct(t) == nil {
			return false
		}
		if o.held == nil {
			o.held = types.Unalias(t)
		}
		return types.Identical(o.held, t)
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		_, made := ast.Unparen(x.X).(*ast.CompositeLit)
		return made && x.Op == token.AND && is(info.TypeOf(x))
	case *ast.CallExpr:
		if builtinName(info, x) == "new" {
			return is(info.TypeOf(x))
		}
		f := staticFunction(info, callee(x))
		return f != nil && is(info.TypeOf(x)) && o.returnsNew(f, depth+1)
	case *ast.Ident:
		v, ok := info.Uses[x].(*types.Var)
		if !ok || v.IsField() || !within(r.decl, v.Pos()) {
			return false
		}
		if !movedOnce(info, r.decl, v, x) {
			return false
		}
		if i := parameterOf(r.fn, v); i >= 0 {
			// The parameter becomes a struct, which could matter for a method.
			if r.fn == o.root || r.fn.Signature().Recv() != nil || !o.callersMove(r, i, depth+1) {
				return false
			}
			field := parameterField(info, r.decl, v)
			if field == nil {
				return false
			}
			o.edits[field.Type] = o.names(derefType(o.held))
			return true
		}
		value, spec := definitionOf(info, r.decl, v)
		if value == nil || !o.fresh(r, value, depth+1) {
			return false
		}
		if types.IsInterface(v.Type()) {
			if spec == nil || spec.Type == nil {
				return false
			}
			o.edits[spec.Type] = o.names(o.held)
		}
		return true
	}
	return false
}

// typeName is a type expression that rewrite fills in, because it can need an
// import.
type typeName struct {
	at *ast.ParenExpr
	t  types.Type
}

func (o *ownedFields) names(t types.Type) func(ast.Node) ast.Node {
	return func(n ast.Node) ast.Node {
		at := &ast.ParenExpr{Lparen: n.Pos(), X: n.(ast.Expr), Rparen: n.End()}
		o.named = append(o.named, typeName{at, t})
		return at
	}
}

// returnsNew reports whether every result of f is a new struct that f does not
// keep.
func (o *ownedField) returnsNew(f *types.Func, depth int) bool {
	if depth > 8 || f.Pkg() == nil || f.Signature().Results().Len() != 1 || len(typeParameters(f)) != 0 {
		return false
	}
	switch f.FullName() {
	case "bytes.NewReader", "strings.NewReader", "bytes.NewBuffer", "bytes.NewBufferString":
		return true
	}
	src, decl := o.table.declaration(f)
	if decl == nil || !sameModule(o.root.Pkg(), f.Pkg()) {
		return false
	}
	ok, some := true, false
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			some = true
			ok = ok && len(x.Results) == 1 && o.newResult(src.info, decl, x.Results[0], depth)
		}
		return ok
	})
	return ok && some
}

func (o *ownedField) newResult(info *types.Info, decl *ast.FuncDecl, e ast.Expr, depth int) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		_, made := ast.Unparen(x.X).(*ast.CompositeLit)
		return made && x.Op == token.AND
	case *ast.CallExpr:
		if builtinName(info, x) == "new" {
			return true
		}
		f := staticFunction(info, callee(x))
		return f != nil && o.returnsNew(f, depth+1)
	case *ast.Ident:
		// A variable whose fields the function sets.
		v, ok := info.Uses[x].(*types.Var)
		if !ok || !within(decl.Body, v.Pos()) {
			return false
		}
		value, _ := definitionOf(info, decl, v)
		if value == nil || !o.newResult(info, decl, value, depth+1) {
			return false
		}
		plain := true
		inspectParents(decl.Body, func(n ast.Node, parents []ast.Node) {
			if id, isIdent := n.(*ast.Ident); !isIdent || info.Uses[id] != v {
				return
			}
			switch p := parents[len(parents)-1].(type) {
			case *ast.ReturnStmt:
			case *ast.SelectorExpr:
				sel := info.Selections[p]
				plain = plain && sel != nil && sel.Kind() == types.FieldVal
				switch parents[len(parents)-2].(type) {
				case *ast.AssignStmt, *ast.BinaryExpr, *ast.CallExpr, *ast.IncDecStmt:
				default:
					plain = false // It could keep the address of the field.
				}
			default:
				plain = false
			}
		})
		return plain
	}
	return false
}

// callersMove reports whether every call of r in reach passes a new struct as
// parameter i, and nothing else mentions r.
func (o *ownedField) callersMove(r reached, i, depth int) bool {
	if r.fn.Signature().Variadic() && i == r.fn.Signature().Params().Len()-1 {
		return false
	}
	ok := true
	for _, from := range o.reach {
		info := from.src.info
		called := map[*ast.Ident]bool{}
		ast.Inspect(from.decl.Body, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.CallExpr:
				if staticFunction(info, callee(x)) != r.fn {
					break
				}
				switch fun := callee(x).(type) {
				case *ast.Ident:
					called[fun] = true
				case *ast.SelectorExpr:
					called[fun.Sel] = info.Selections[fun] == nil || info.Selections[fun].Kind() == types.MethodVal
				}
				if ok = ok && len(x.Args) == r.fn.Signature().Params().Len() && o.fresh(from, x.Args[i], depth); ok {
					o.take(from, x.Args[i])
				}
			case *ast.Ident:
				if info.Uses[x] == r.fn {
					ok = ok && called[x]
				}
			}
			return ok
		})
	}
	return ok
}

// movedOnce reports whether use is the only one of v in decl, and Go evaluates it
// at most once for each value of v.
func movedOnce(info *types.Info, decl *ast.FuncDecl, v *types.Var, use *ast.Ident) bool {
	ok := true
	inspectParents(decl, func(n ast.Node, parents []ast.Node) {
		id, isIdent := n.(*ast.Ident)
		if !isIdent || info.Uses[id] != v {
			return
		}
		if id != use {
			ok = false
			return
		}
		for _, p := range parents {
			switch p := p.(type) {
			case *ast.ForStmt:
				ok = ok && within(p.Body, v.Pos())
			case *ast.RangeStmt:
				ok = ok && within(p.Body, v.Pos())
			case *ast.FuncLit:
				ok = ok && within(p.Body, v.Pos())
			}
		}
	})
	ast.Inspect(decl, func(n ast.Node) bool {
		if b, jump := n.(*ast.BranchStmt); jump && b.Tok == token.GOTO {
			ok = false
		}
		return ok
	})
	return ok
}

func parameterOf(f *types.Func, v *types.Var) int {
	return slices.Index(slices.Collect(f.Signature().Params().Variables()), v)
}

// parameterField returns the field of the declaration for v alone, or nil.
func parameterField(info *types.Info, decl *ast.FuncDecl, v *types.Var) *ast.Field {
	for _, f := range decl.Type.Params.List {
		if len(f.Names) == 1 && info.Defs[f.Names[0]] == v {
			return f
		}
	}
	return nil
}

// definitionOf returns the value that the declaration of v gives it.
func definitionOf(info *types.Info, decl *ast.FuncDecl, v *types.Var) (value ast.Expr, spec *ast.ValueSpec) {
	writes := 0
	ast.Inspect(decl, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for i, e := range x.Lhs {
				id, ok := ast.Unparen(e).(*ast.Ident)
				if !ok || info.ObjectOf(id) != v {
					continue
				}
				if writes++; x.Tok == token.DEFINE && info.Defs[id] == v && len(x.Lhs) == len(x.Rhs) {
					value = x.Rhs[i]
				}
			}
		case *ast.ValueSpec:
			for i, id := range x.Names {
				if info.Defs[id] == v && len(x.Values) == len(x.Names) {
					writes++
					value = x.Values[i]
					if len(x.Names) == 1 {
						spec = x
					}
				}
			}
		case *ast.UnaryExpr:
			if id, ok := ast.Unparen(x.X).(*ast.Ident); ok && x.Op == token.AND && info.Uses[id] == v {
				writes++
			}
		}
		return true
	})
	if writes != 1 {
		return nil, nil
	}
	return value, spec
}

// declaredField finds the declaration of the field.
func (o *ownedField) declaredField() *ast.Field {
	src := o.table.packages[o.owner.Obj().Pkg()]
	if src == nil {
		return nil
	}
	var out *ast.Field
	for _, file := range src.syntax {
		if !within(file, o.field.Pos()) {
			continue
		}
		ast.Inspect(file, func(n ast.Node) bool {
			if f, ok := n.(*ast.Field); ok && len(f.Names) == 1 && src.info.Defs[f.Names[0]] == o.field {
				out = f
			}
			return out == nil
		})
	}
	return out
}

func (o *ownedField) fieldType() ast.Expr {
	if f := o.declaredField(); f != nil {
		return f.Type
	}
	return nil
}

// declare changes the type of the field.
func (o *ownedField) declare() bool {
	t := o.fieldType()
	if t == nil {
		return false
	}
	elem := derefType(o.held)
	o.edits[t] = o.names(elem)
	return true
}

// containsType reports whether a value of type t contains one of type owner, so
// that a copy of it copies the owner, or can make an empty one.
func containsType(t types.Type, owner *types.Named) bool {
	seen := map[types.Type]bool{}
	var holds func(types.Type) bool
	holds = func(t types.Type) bool {
		t = types.Unalias(t)
		if seen[t] {
			return false
		}
		seen[t] = true
		if sameContents(t, owner) {
			return true
		}
		switch u := t.Underlying().(type) {
		case *types.Struct:
			for f := range u.Fields() {
				if holds(f.Type()) {
					return true
				}
			}
		case *types.Array:
			return holds(u.Elem())
		case *types.Slice:
			return holds(u.Elem())
		case *types.Chan:
			return holds(u.Elem())
		case *types.Map:
			return holds(u.Key()) || holds(u.Elem())
		case *types.Pointer:
			// A pointer to a list of owners reaches the list.
			if _, list := types.Unalias(u.Elem()).(*types.Named); !list {
				return holds(u.Elem())
			}
		case *types.Tuple:
			for v := range u.Variables() {
				if holds(v.Type()) {
					return true
				}
			}
		}
		return false
	}
	return holds(t)
}

// sameContents is also true for another name of the struct, because pointers to
// the two types can be converted to each other.
func sameContents(t types.Type, owner *types.Named) bool {
	return types.IdenticalIgnoreTags(t.Underlying(), owner.Underlying())
}

// leadsToType reports whether code can reach a value of type to from one of type t.
func leadsToType(t types.Type, to *types.Named) bool {
	return reachesType(t, func(t types.Type) bool { return sameContents(t, to) }, map[types.Type]bool{})
}

func reachesType(t types.Type, match func(types.Type) bool, seen map[types.Type]bool) bool {
	t = types.Unalias(t)
	if t == nil || seen[t] {
		return false
	}
	seen[t] = true
	if match(t) {
		return true
	}
	next := func(t types.Type) bool { return reachesType(t, match, seen) }
	if named, ok := t.(*types.Named); ok {
		for a := range named.TypeArgs().Types() {
			if next(a) {
				return true
			}
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if next(f.Type()) {
				return true
			}
		}
	case *types.Array:
		return next(u.Elem())
	case *types.Slice:
		return next(u.Elem())
	case *types.Chan:
		return next(u.Elem())
	case *types.Pointer:
		return next(u.Elem())
	case *types.Map:
		return next(u.Key()) || next(u.Elem())
	case *types.Signature:
		return slices.ContainsFunc(append(tupleTypes(u.Params()), tupleTypes(u.Results())...), next)
	case *types.Interface:
		for m := range u.Methods() {
			if next(m.Signature()) {
				return true
			}
		}
	}
	return false
}

// inspectParents is ast.Inspect with the nodes around each node.
func inspectParents(root ast.Node, visit func(n ast.Node, parents []ast.Node)) {
	var stack []ast.Node
	ast.Inspect(root, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) != 0 {
			visit(n, stack)
		}
		stack = append(stack, n)
		return true
	})
}

// cloneNode copies a node and what is below it. An edit gets the copy of its
// node and returns what takes its place.
func cloneNode(from ast.Node, edits map[ast.Node]func(ast.Node) ast.Node) ast.Node {
	old := reflect.ValueOf(from).Elem()
	out := reflect.New(old.Type())
	for i := range old.NumField() {
		f, to := old.Field(i), out.Elem().Field(i)
		switch {
		case f.Type() == reflect.TypeFor[*ast.CommentGroup]() || f.Type() == reflect.TypeFor[[]*ast.CommentGroup]() || f.Type() == reflect.TypeFor[*ast.Object]() || f.Type() == reflect.TypeFor[*ast.Scope]():
		case f.Type() == reflect.TypeFor[[]*ast.Ident]() && old.Type() == reflect.TypeFor[ast.File]():
		case f.Kind() == reflect.Slice && f.Type().Elem().Implements(nodeType):
			if f.IsNil() {
				continue
			}
			list := reflect.MakeSlice(f.Type(), f.Len(), f.Len())
			for j := range f.Len() {
				list.Index(j).Set(reflect.ValueOf(cloneNode(f.Index(j).Interface().(ast.Node), edits)))
			}
			to.Set(list)
		case f.Type().Implements(nodeType):
			if !f.IsNil() {
				to.Set(reflect.ValueOf(cloneNode(f.Interface().(ast.Node), edits)))
			}
		default:
			to.Set(f)
		}
	}
	n := out.Interface().(ast.Node)
	if edit := edits[from]; edit != nil {
		return edit(n)
	}
	return n
}

// rewrite makes the new packages and returns the root in them, or nil if they
// do not hold.
func (o *ownedFields) rewrite(prog *ssa.Program, sizes types.Sizes) (root *ssa.Function, made []*types.Package) {
	bodies := map[*ast.FuncDecl]bool{}
	for _, r := range o.reach {
		bodies[r.decl] = true
	}
	olds := o.affected()
	news := map[*types.Package]*types.Package{}
	var built []*ssa.Package
	for _, old := range olds {
		src := o.table.packages[old]
		info := newInfo()
		imports := packageImporter{}
		for _, p := range old.Imports() {
			imports[p.Path()] = p
		}
		var files []*ast.File
		for _, from := range src.syntax {
			edits := maps.Clone(o.edits)
			for _, d := range from.Decls {
				if decl, ok := d.(*ast.FuncDecl); ok && !bodies[decl] {
					edits[decl] = func(n ast.Node) ast.Node { n.(*ast.FuncDecl).Body = nil; return n }
				}
			}
			o.named = nil
			file := cloneNode(from, edits).(*ast.File)
			// Nothing calls these, and Go wants a body.
			file.Decls = slices.DeleteFunc(file.Decls, func(d ast.Decl) bool {
				decl, ok := d.(*ast.FuncDecl)
				return ok && decl.Recv == nil && decl.Body == nil && (decl.Name.Name == "init" || decl.Name.Name == "main" || decl.Name.Name == "_" || decl.Type.TypeParams != nil)
			})
			o.importTypes(file, old, imports)
			files = append(files, file)
		}
		for path, p := range imports {
			if n := news[p]; n != nil {
				imports[path] = n
			}
		}
		failed := false
		config := types.Config{Importer: imports, Sizes: sizes, GoVersion: old.GoVersion(), Error: func(err error) {
			problem, ok := err.(types.Error)
			failed = failed || !ok || !problem.Soft // A missing body can leave an import unused.
		}}
		pkg, _ := config.Check(old.Path(), prog.Fset, files, info)
		if failed || pkg == nil || !o.sameVariables(old, pkg, news, files, info) {
			return nil, made
		}
		news[old] = pkg
		o.table.packages[pkg] = &packageSource{info: info, syntax: files, temporary: true}
		made = append(made, pkg)
		built = append(built, prog.CreatePackage(pkg, files, info, false))
	}
	for _, p := range built {
		if !builds(p) {
			return nil, made
		}
	}
	pkg := news[o.root.Pkg()]
	if pkg == nil {
		return nil, made
	}
	recv := o.root.Signature().Recv()
	if recv == nil {
		f, ok := pkg.Scope().Lookup(o.root.Name()).(*types.Func)
		if !ok {
			return nil, made
		}
		return prog.FuncValue(f), made
	}
	owner := ownerOf(recv.Type())
	if owner == nil {
		return nil, made
	}
	t, ok := pkg.Scope().Lookup(owner.Obj().Name()).(*types.TypeName)
	if !ok {
		return nil, made
	}
	m, _, _ := types.LookupFieldOrMethod(types.NewPointer(t.Type()), true, pkg, o.root.Name())
	f, ok := m.(*types.Func)
	if !ok {
		return nil, made
	}
	return prog.FuncValue(f), made
}

func ownerOf(t types.Type) *types.Named {
	if ptr, ok := types.Unalias(t).(*types.Pointer); ok {
		t = ptr.Elem()
	}
	named, _ := types.Unalias(t).(*types.Named)
	return named
}

// affected returns the packages of the module with a change and those on the way
// from the root to one, each after what it imports.
func (o *ownedFields) affected() []*types.Package {
	changed := map[*types.Package]bool{}
	for f := range o.held {
		changed[f.Pkg()] = true
	}
	for _, r := range o.reach {
		for n := range o.edits {
			if within(r.decl, n.Pos()) {
				changed[r.fn.Pkg()] = true
				break
			}
		}
	}
	var out []*types.Package
	seen := map[*types.Package]bool{}
	var visit func(*types.Package) bool
	visit = func(p *types.Package) bool {
		if seen[p] || !sameModule(o.root.Pkg(), p) || o.table.packages[p] == nil {
			return slices.Contains(out, p)
		}
		seen[p] = true
		found := changed[p]
		for _, q := range p.Imports() {
			found = visit(q) || found
		}
		if found {
			out = append(out, p)
		}
		return found
	}
	visit(o.root.Pkg())
	return out
}

type packageImporter map[string]*types.Package

func (m packageImporter) Import(path string) (*types.Package, error) {
	if p := m[path]; p != nil {
		return p, nil
	}
	return nil, fmt.Errorf("package %s is not loaded", path)
}

// importTypes writes the names of the types that the edits put into file.
func (o *ownedFields) importTypes(file *ast.File, pkg *types.Package, imports packageImporter) {
	added := map[*types.Package]string{}
	for _, n := range o.named {
		t, pointer := n.t, false
		if ptr, ok := types.Unalias(t).(*types.Pointer); ok {
			t, pointer = ptr.Elem(), true
		}
		obj := types.Unalias(t).(*types.Named).Obj()
		pos := n.at.Lparen
		var x ast.Expr = &ast.Ident{NamePos: pos, Name: obj.Name()}
		if obj.Pkg() != pkg {
			name := added[obj.Pkg()]
			if name == "" {
				name = fmt.Sprintf("held%d", len(added))
				added[obj.Pkg()] = name
				imports[obj.Pkg().Path()] = obj.Pkg()
				file.Decls = slices.Insert(file.Decls, 0, ast.Decl(&ast.GenDecl{Tok: token.IMPORT, TokPos: file.Name.End(), Specs: []ast.Spec{
					&ast.ImportSpec{Name: &ast.Ident{NamePos: file.Name.End(), Name: name}, Path: &ast.BasicLit{ValuePos: file.Name.End(), Kind: token.STRING, Value: strconv.Quote(obj.Pkg().Path())}},
				}}))
			}
			x = &ast.SelectorExpr{X: &ast.Ident{NamePos: pos, Name: name}, Sel: x.(*ast.Ident)}
		}
		if pointer {
			x = &ast.StarExpr{Star: pos, X: x}
		}
		n.at.X = x
	}
}

// sameVariables lets the new package use the package variables of the old one,
// so that what the rest of the program does with them still counts. It fails for
// a variable whose type has changed, or that can hold a value of such a type.
func (o *ownedFields) sameVariables(old, pkg *types.Package, news map[*types.Package]*types.Package, files []*ast.File, info *types.Info) bool {
	olds := map[*types.Package]*types.Package{pkg: old}
	for from, to := range news {
		olds[to] = from
	}
	again := map[*types.Package]bool{}
	for _, from := range olds {
		again[from] = true
	}
	for _, file := range files {
		for _, d := range file.Decls {
			decl, ok := d.(*ast.FuncDecl)
			if !ok || decl.Body == nil {
				continue
			}
			ast.Inspect(decl.Body, func(n ast.Node) bool {
				id, isIdent := n.(*ast.Ident)
				v, isVar := info.Uses[id].(*types.Var)
				if !isIdent || !isVar || v.IsField() || v.Pkg() == nil || olds[v.Pkg()] == nil || v.Parent() != v.Pkg().Scope() {
					return ok
				}
				if reachesType(v.Type(), func(t types.Type) bool {
					named, isNamed := t.(*types.Named)
					return isNamed && olds[named.Obj().Pkg()] != nil
				}, map[types.Type]bool{}) {
					ok = false
					return false
				}
				was, isVar := olds[v.Pkg()].Scope().Lookup(v.Name()).(*types.Var)
				if !isVar || !o.keepsTypes(was, again, map[*types.Var]bool{}) {
					ok = false
					return false
				}
				info.Uses[id] = was
				return ok
			})
			if !ok {
				return false
			}
		}
	}
	return true
}

// keepsTypes reports whether v, a package variable, cannot hide a value whose
// type is declared in one of the packages in again,
// which have new copies. An error does so here:
//
//	var ErrEmpty error = codeError{3}
//
// The new package has a codeError of its own, so ErrEmpty.(codeError) would fail
// there.
func (o *ownedFields) keepsTypes(v *types.Var, again map[*types.Package]bool, seen map[*types.Var]bool) bool {
	hides := func(t types.Type) bool {
		switch t.Underlying().(type) {
		case *types.Interface, *types.Signature:
			return true
		}
		return false
	}
	if seen[v] || !reachesType(v.Type(), hides, map[types.Type]bool{}) {
		return true
	}
	seen[v] = true
	info := o.table.packages[v.Pkg()].info
	i := slices.IndexFunc(info.InitOrder, func(i *types.Initializer) bool { return slices.Contains(i.Lhs, v) })
	if i < 0 {
		return false // Only an assignment can give it a value.
	}
	changed := func(t types.Type) bool {
		named, ok := t.(*types.Named)
		return ok && again[named.Obj().Pkg()]
	}
	ok := true
	ast.Inspect(info.InitOrder[i].Rhs, func(n ast.Node) bool {
		if e, isExpr := n.(ast.Expr); isExpr && reachesType(info.TypeOf(e), changed, map[types.Type]bool{}) {
			ok = false
		}
		if id, isIdent := n.(*ast.Ident); isIdent {
			switch used := info.Uses[id].(type) {
			case *types.Func:
				ok = ok && !again[used.Pkg()] // Its result can hide such a value too.
			case *types.Var:
				if again[used.Pkg()] && used.Parent() == used.Pkg().Scope() {
					ok = ok && o.keepsTypes(used, again, seen)
				}
			}
		}
		return ok
	})
	return ok
}
