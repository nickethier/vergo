package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// sourceTable finds the syntax of the functions of a program. All roots of the
// program share it.
type sourceTable struct {
	packages map[*types.Package]*packageSource
	uses     map[*types.Func]copyReason        // see reason
	sealed   map[sealedMethod]sealedInterface  // see implementers
	steps    map[*ssa.Function][]interfaceStep // see interfaceSteps
	mentions map[*types.Func]mentioned         // see calls
	// The rest is for foreignType.
	config    packages.Config // how the program was loaded
	module    []*packages.Package
	moduleErr error
	foreign   map[string]string
	builder   *bool                                 // see knowsBuilder
	sorts     *types.Package                        // see sorts.go
	readers   map[*types.Package]*types.Func        // see readFunction
	changed   map[string]string                     // see changedBy
	messages  *bool                                 // see knowsErrors
	keepsNil  map[token.Pos]bool                    // calls append(nil, x...) in copies that return nil only if x is nil
	sets      map[string]*types.Func                // see setFunction
	hands     map[*types.Func]bool                  // see handsOver
	looks     map[types.Object]bool                 // see looksAt
	changes   map[types.Object]bool                 // see changesPointer
	lists     map[*types.Func]map[types.Object]bool // see changedLists
	elements  map[types.Object]bool                 // see onlyElements
	returned  map[*types.Func]returnedPointer       // see made_pointers.go
	base64    *bool                                 // see knowsBase64

	comparableErrors *bool // see safeErrors
}

type packageSource struct {
	info   *types.Info
	syntax []*ast.File
	decls  map[*types.Func]*ast.FuncDecl
	files  map[*ast.FuncDecl]*ast.File
	writes map[ast.Node]*variableUses // by declaration
	// expressions has a function literal for each method expression, such as
	// time.Time.Compare, that stands for a function value.
	expressions map[*ast.SelectorExpr]*ast.FuncLit
	// temporary is set for a package that ownedRoot made for one root.
	temporary bool
	choice    *functionChoice // for a function that has no source, see function_tables.go
}

func newSourceTable(ps []*packages.Package, cfg packages.Config) *sourceTable {
	t := &sourceTable{packages: map[*types.Package]*packageSource{}, uses: map[*types.Func]copyReason{}, sealed: map[sealedMethod]sealedInterface{}, steps: map[*ssa.Function][]interfaceStep{}, config: cfg, foreign: map[string]string{}, keepsNil: map[token.Pos]bool{}}
	packages.Visit(ps, nil, func(p *packages.Package) {
		if p.Types != nil && p.TypesInfo != nil && len(p.Syntax) != 0 {
			t.packages[p.Types] = &packageSource{info: p.TypesInfo, syntax: p.Syntax}
		}
	})
	return t
}

// lasting reports whether p belongs to the program itself, so that what is known
// about it is worth keeping for other roots.
func (t *sourceTable) lasting(p *types.Package) bool {
	return t != nil && t.packages[p] != nil && !t.packages[p].temporary
}

// declaration returns the declaration of f with its body, or nil.
func (t *sourceTable) declaration(f *types.Func) (*packageSource, *ast.FuncDecl) {
	if t == nil || f == nil {
		return nil, nil
	}
	src := t.packages[f.Pkg()]
	if src == nil {
		return nil, nil
	}
	src.prepare()
	return src, src.decls[f.Origin()]
}

func (src *packageSource) prepare() {
	if src.decls == nil {
		src.decls, src.files, src.writes = map[*types.Func]*ast.FuncDecl{}, map[*ast.FuncDecl]*ast.File{}, map[ast.Node]*variableUses{}
		for _, file := range src.syntax {
			for _, d := range file.Decls {
				if decl, ok := d.(*ast.FuncDecl); ok && decl.Body != nil {
					if obj, ok := src.info.Defs[decl.Name].(*types.Func); ok {
						src.decls[obj], src.files[decl] = decl, file
					}
				}
			}
		}
	}
}

// copyReason says why a copy of a function can help.
type copyReason struct {
	functions bool // It makes a function value or calls a function that takes one.
	parts     bool // It passes a pointer to a field, see struct_parts.go.
	texts     bool // It writes to a strings.Builder, converts characters or calls a function of library_stands.go, see text_builders.go and text_runes.go.
	locks     bool // It takes a lock, see locks.go.
	reserves  bool // It moves a slice to larger memory, see reserved_capacity.go.
	reveals   bool // It passes a pointer to a struct as an interface, see revealed.go.
	contexts  bool // It asks a context or waits for a timer, see contexts.go.
	lends     bool // It passes the address of a local variable, see more_copies.go.
	chains    bool // It passes on a pointer to a struct that it makes, see made_pointers.go.
	writes    bool // It changes elements of a slice in a local variable, see more_copies.go.
	branches  bool // It has many branches in a row, see long_branches.go.
	lists     bool // It calls a function that returns a list of functions, see returned_lists.go.
	changed   bool // It calls a function that changes a list of its caller, see changed_lists.go.
	makes     bool // It passes the address of a struct that another function made, see own_pointers.go.
	orders    bool // It loops over a map that it gets, see any_order.go.
	generic   bool // It is generic, calls a generic function or loops over its own map, see generic_copies.go and any_order.go.
}

// needsCopy reports whether there is a reason to copy f. Generic functions are
// one only if generic is set.
func (t *sourceTable) needsCopy(f *types.Func, generic bool) bool {
	r := t.reason(f)
	return r.functions || r.parts || r.texts || r.locks || r.reserves || r.reveals || generic && r.generic
}

// reason looks at f and the functions that it calls in its module. It also looks
// at functions of package strings that write to a builder.
func (t *sourceTable) reason(f *types.Func) copyReason {
	f = f.Origin()
	if known, ok := t.uses[f]; ok {
		return known
	}
	t.uses[f] = copyReason{} // for a function that calls itself
	src, decl := t.declaration(f)
	if decl == nil {
		return copyReason{}
	}
	found, parts, texts, locks, reserves, reveals, lends, writes, contexts, chains, lists, changed, branches, generic := false, false, false, false, false, false, false, len(writtenSlices(src.info, decl.Body)) != 0, false, false, false, false, longBranches(decl), len(typeParameters(f)) != 0
	orders, makes := false, false
	called := map[ast.Expr]bool{}
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		contexts = contexts || n != nil && asksContext(src.info, n)
		texts = texts || n != nil && (asksDigest(src.info, n) || hexCall(src.info, n) != nil || base64Call(src.info, n) != nil)
		switch x := n.(type) {
		case *ast.ValueSpec:
			reveals = reveals || x.Type != nil && hidesPointer(src.info.TypeOf(x.Type)) && slices.ContainsFunc(x.Values, func(e ast.Expr) bool { return structPointer(src.info.TypeOf(e)) != nil })
		case *ast.AssignStmt:
			if !parts {
				v, _, _ := src.elementPointer(decl, x)
				parts = v != nil
			}
			if v, _ := src.ownPointer(decl, x); v != nil {
				lends = true
			} else if !makes {
				v, _ := t.madePointer(src, decl, x, true)
				makes = v != nil
				lends = lends || makes
			}
		case *ast.IfStmt:
			reserves = reserves || reservedSlice(src.info, x) != nil
		case *ast.RangeStmt:
			found = found || isFunctionType(src.info.TypeOf(x.X))
			own := ownMapLoop(src.info, x, decl.Body)
			generic, orders = generic || own, orders || !own && ownMapLoop(src.info, x, decl)
		case *ast.DeferStmt:
			if lit, ok := ast.Unparen(x.Call.Fun).(*ast.FuncLit); ok {
				called[lit] = true
			}
		case *ast.FuncLit:
			found = found || !called[x]
		case *ast.CallExpr:
			fun := ast.Unparen(x.Fun)
			lists = lists || returnsList(src.info, x)
			chains = chains || t.passesPointer(src.info, x)
			parts = parts || lendsPart(src.info, x)
			lends = lends || lendsAddress(src.info, x)
			reveals = reveals || revealsArgument(src.info, x) || revealsConversion(src.info, x)
			texts = texts || runeFunction(src.info, x) != ""
			changed = changed || builtinName(src.info, x) == "copy" || changesPart(src.info, x)
			generic = generic || choosesText(src.info, x) || builtinName(src.info, x) == "copy"
			switch i := fun.(type) {
			case *ast.IndexExpr:
				fun = i.X
			case *ast.IndexListExpr:
				fun = i.X
			}
			called[fun] = true
			if s, ok := fun.(*ast.SelectorExpr); ok {
				called[s.Sel] = true
			}
			if g := staticFunction(src.info, fun); g != nil {
				takes := takesFunctions(g.Signature())
				found = found || takes
				generic = generic || copiedGeneric(g) || sorterOf(g) != ""
				_, isLock, _ := lockMethod(g)
				locks = locks || isLock
				texts = texts || libraryCopy(g) || searchesSet(src.info, x) || writesBuilder(g) || len(builderArguments(src.info, x)) != 0
				if sameModule(f.Pkg(), g.Pkg()) {
					r := t.reason(g)
					found, parts, texts, locks, reserves, reveals, lends, writes, contexts, chains, lists, changed, branches, generic = found || r.functions, parts || r.parts, texts || r.texts, locks || r.locks, reserves || r.reserves, reveals || r.reveals, lends || r.lends, writes || r.writes, contexts || r.contexts, chains || r.chains, lists || r.lists, changed || r.changed || len(t.changedLists(g)) != 0, branches || r.branches, generic || r.generic
					orders, makes = orders || r.orders, makes || r.makes
				} else if copiesTexts(g.Pkg()) {
					texts = texts || t.reason(g).texts
				} else if reservesTexts(g.Pkg()) {
					reserves = reserves || t.reason(g).reserves
				}
			}
		case *ast.SelectorExpr:
			if sel := src.info.Selections[x]; sel != nil {
				found = found || sel.Kind() == types.MethodVal && !called[x]
				called[x.Sel] = true
			}
		case *ast.Ident:
			switch o := src.info.Uses[x].(type) {
			case *types.Func:
				found = found || !called[x]
			case *types.Var:
				// A table of functions, see function_tables.go.
				found = found || !o.IsField() && o.Pkg() != nil && o.Parent() == o.Pkg().Scope() && holdsTable(o.Type())
			}
		}
		return !found || !parts || !texts || !locks || !reserves || !reveals || !lends || !writes || !contexts || !chains || !lists || !changed || !branches || !generic || !orders || !makes
	})
	t.uses[f] = copyReason{functions: found, parts: parts, texts: texts, locks: locks, reserves: reserves, reveals: reveals, lends: lends, writes: writes, contexts: contexts, chains: chains, lists: lists, changed: changed, branches: branches, generic: generic, orders: orders, makes: makes}
	return t.uses[f]
}

// staticFunction returns the declared function or method that e names, or nil.
func staticFunction(info *types.Info, e ast.Expr) *types.Func {
	switch x := e.(type) {
	case *ast.Ident:
		f, _ := info.Uses[x].(*types.Func)
		return f
	case *ast.SelectorExpr:
		f, _ := info.Uses[x.Sel].(*types.Func)
		return f
	}
	return nil
}

func tupleTypes(t *types.Tuple) []types.Type {
	var out []types.Type
	for v := range t.Variables() {
		out = append(out, v.Type())
	}
	return out
}

func isFunctionType(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, param := types.Unalias(t).(*types.TypeParam); param {
		return false
	}
	_, ok := t.Underlying().(*types.Signature)
	return ok
}

// isFunctionList is true for a type such as []Option.
func isFunctionList(t types.Type) bool {
	if t == nil {
		return false
	}
	s, ok := t.Underlying().(*types.Slice)
	return ok && isFunctionType(s.Elem())
}

// takesFunctions reports whether a parameter is a function, or holds functions
// in a list or in the fields of structs.
func takesFunctions(sig *types.Signature) bool {
	return slices.ContainsFunc(tupleTypes(sig.Params()), func(t types.Type) bool {
		return holdsFunctions(t) || isFunctionStruct(t) || isStructList(t)
	})
}

func holdsFunctions(t types.Type) bool { return isFunctionType(t) || isFunctionList(t) }

// sameModule compares import paths, because not every load asks for modules.
func sameModule(a, b *types.Package) bool {
	if a == nil || b == nil {
		return false
	}
	return a == b || modulePrefix(a.Path()) == modulePrefix(b.Path())
}

func modulePrefix(path string) string {
	path = strings.TrimSuffix(path, "_test")
	host, _, _ := strings.Cut(path, "/")
	if !strings.Contains(host, ".") {
		return host
	}
	slashes := 0
	for i := range len(path) {
		if path[i] == '/' {
			if slashes++; slashes == 3 {
				return path[:i]
			}
		}
	}
	return path
}

// variableUses says how one declaration, with the literals in it, uses its
// local variables.
type variableUses struct {
	assigned map[types.Object]int  // assignments, with the declaration as one
	shared   map[types.Object]bool // its address is taken, or changed
	captured map[types.Object]bool // a literal uses it
	changed  map[types.Object]bool // a literal around which it is declared writes it
}

func (src *packageSource) variableUses(decl ast.Node) *variableUses {
	if u := src.writes[decl]; u != nil {
		return u
	}
	u := &variableUses{map[types.Object]int{}, map[types.Object]bool{}, map[types.Object]bool{}, map[types.Object]bool{}}
	src.writes[decl] = u
	info := src.info
	var literals []*ast.FuncLit
	outside := func(o types.Object) bool {
		return len(literals) != 0 && !within(literals[len(literals)-1], o.Pos())
	}
	write := func(e ast.Expr) {
		if id := storedVariable(info, e); id != nil {
			if o := info.ObjectOf(id); o != nil {
				u.assigned[o]++
				if outside(o) {
					u.shared[o], u.changed[o] = true, true
				}
			}
		}
	}
	share := func(e ast.Expr) {
		if id := storedVariable(info, e); id != nil {
			u.shared[info.ObjectOf(id)] = true
		}
	}
	var visit func(ast.Node) bool
	visit = func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			literals = append(literals, x)
			ast.Inspect(x.Type, visit)
			ast.Inspect(x.Body, visit)
			literals = literals[:len(literals)-1]
			return false
		case *ast.Field:
			for _, name := range x.Names {
				if o := info.Defs[name]; o != nil {
					u.assigned[o]++
				}
			}
		case *ast.ValueSpec:
			for _, name := range x.Names {
				if o := info.Defs[name]; o != nil {
					u.assigned[o]++
				}
			}
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				write(e)
			}
		case *ast.IncDecStmt:
			write(x.X)
		case *ast.RangeStmt:
			if x.Key != nil {
				write(x.Key)
			}
			if x.Value != nil {
				write(x.Value)
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				share(x.X)
			}
		case *ast.SliceExpr:
			if _, ok := info.TypeOf(x.X).Underlying().(*types.Array); ok {
				share(x.X)
			}
		case *ast.SelectorExpr:
			if sel := info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal && !isPointerType(info.TypeOf(x.X)) {
				if recv := sel.Obj().(*types.Func).Signature().Recv(); recv != nil && isPointerType(recv.Type()) {
					share(x.X)
				}
			}
		case *ast.Ident:
			if o, ok := info.Uses[x].(*types.Var); ok && outside(o) {
				u.captured[o] = true
			}
		}
		return true
	}
	ast.Inspect(decl, visit)
	return u
}

func within(n ast.Node, pos token.Pos) bool { return n.Pos() <= pos && pos < n.End() }

func isPointerType(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

// storedVariable returns the variable whose own memory e is a part of. It is
// nil if a pointer or a slice leads to e.
func storedVariable(info *types.Info, e ast.Expr) *ast.Ident {
	for {
		switch x := e.(type) {
		case *ast.Ident:
			if _, ok := info.ObjectOf(x).(*types.Var); ok {
				return x
			}
			return nil
		case *ast.ParenExpr:
			e = x.X
		case *ast.SelectorExpr:
			sel := info.Selections[x]
			if sel == nil || sel.Indirect() {
				return nil
			}
			e = x.X
		case *ast.IndexExpr:
			if t := info.TypeOf(x.X); t == nil {
				return nil
			} else if _, ok := t.Underlying().(*types.Array); !ok {
				return nil
			}
			e = x.X
		default:
			return nil
		}
	}
}
