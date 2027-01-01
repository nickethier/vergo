package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math"
	"reflect"
	"slices"
)

// copyUnit makes one copy of a declared function or a function literal. See
// function_copies.go. Its maps have objects of the source as keys and objects
// of the copy as values.
type copyUnit struct {
	c     *copier
	src   *packageSource
	decl  *ast.FuncDecl // around node, or node itself
	node  ast.Node
	pkg   *copyPackage
	name  string
	uses  *variableUses
	subst map[*types.TypeParam]types.Type

	vars      map[types.Object]*types.Var
	origin    map[*types.Var]types.Object // the inverse of vars
	refs      map[types.Object]*types.Var // variables around a literal that the copy has the address of
	known     map[types.Object]*functionVar
	constants map[types.Object]int64 // indexes of loops that are written out
	labels    map[types.Object]*types.Label
	owned     map[*types.Var]bool
	states    map[types.Object]stateRef    // see shared_state.go
	local     *types.Var                   // the struct that the copy declares for them, or nil
	parts     map[types.Object]*structPart // see struct_parts.go
	lent      []*structPart
	texts     map[types.Object]*textVar     // see text_builders.go
	returns   bool                          // The copy returns a text and whether there is one, see outlined_switch.go.
	gives     []*types.Var                  // the builders that the copy returns, see text_calls.go
	elements  map[*ast.IndexExpr]*ast.Ident // see functionCode
	// comparisons are arguments of a sort function that are already known.
	comparisons map[ast.Expr]*functionValue
	// ready are arguments that are already copied, see sortList.
	ready map[ast.Expr]ast.Expr

	revealed map[types.Object]types.Type // the pointers in interface variables, see revealed.go
	settled  map[types.Object]bool       // variables that say whether a type assertion succeeds
	missing  map[types.Object]bool       // variables that hold nil because one failed
	inputs   []ownInput                  // the pointers that a rule gets, see own_pointers.go

	// maybe is set in code that may not run exactly once, or not after the
	// code before it in the source.
	maybe           int
	proceed, finish *types.Label // for continue and break in a loop that is written out
	literals        int
	outer           bool                          // see attempt
	unfollowed      bool                          // in a literal that stays where it is
	inlineState                                   // see inline.go
	contextState                                  // see contexts.go
	digestState                                   // see digests.go
	splits          map[types.Object][]*types.Var // see split_structs.go

	repeats    int                            // loops around the current code
	sites      map[types.Object]*variableSite // where the variables in known are declared
	positions  map[types.Object]*listPosition // indexes of loops over lists with elements that may not be there
	objects    map[types.Object]*functionObject
	chained    map[ast.Expr]*functionObject // calls that return such a struct, see chain
	constructs bool                         // The code returns a struct with functions, see function_objects.go.
	left       bool                         // Code that is inline may have returned.
	loopLabel  types.Object                 // the label of the loop that passes writes out next
}

func (u *copyUnit) start() {
	u.c.slices = u.c.slices || trustedSlices(u.decl)
	u.uses = u.src.variableUses(u.decl)
	u.vars, u.origin = map[types.Object]*types.Var{}, map[*types.Var]types.Object{}
	u.refs, u.known = map[types.Object]*types.Var{}, map[types.Object]*functionVar{}
	u.constants, u.labels = map[types.Object]int64{}, map[types.Object]*types.Label{}
	u.values, u.jumps = map[types.Object]*types.TypeAndValue{}, map[types.Object]loopLabels{}
	u.pointees, u.targets = map[types.Object]*types.Var{}, map[ast.Expr]*types.Var{}
	if u.names == nil {
		u.names = map[types.Object]*listName{}
	}
	u.sites, u.positions, u.objects = map[types.Object]*variableSite{}, map[types.Object]*listPosition{}, map[types.Object]*functionObject{}
	u.chained = map[ast.Expr]*functionObject{}
	u.owned, u.parts = map[*types.Var]bool{}, map[types.Object]*structPart{}
	u.direct = u.direct || u.allHanded()
	u.findSplits()
	u.share()
	u.findTexts()
	u.findDigests()
}

func (u *copyUnit) fail(pos token.Pos, msg string) { u.failBecause(pos, msg, nil) }

func (u *copyUnit) failBecause(pos token.Pos, msg string, cause error) {
	panic(copyError{pos: pos, msg: msg, cause: cause})
}

func (u *copyUnit) typ(t types.Type, pos token.Pos) types.Type {
	if len(u.subst) == 0 || t == nil {
		return t
	}
	out := substitute(t, u.subst)
	if out == nil {
		u.fail(pos, "unsupported generic type "+t.String())
	}
	return out
}

// around reports whether o is a variable of the declaration, rather than of a
// package or a struct.
func (u *copyUnit) around(o *types.Var) bool {
	return !o.IsField() && within(u.decl, o.Pos()) && o.Parent() != o.Pkg().Scope()
}

func (u *copyUnit) define(o types.Object, v *types.Var) {
	if o != nil {
		u.vars[o], u.origin[v] = v, o
	}
}

// variable returns the copy of a local variable.
func (u *copyUnit) variable(o *types.Var) *types.Var {
	if v := u.vars[o]; v != nil {
		return v
	}
	if _, ok := u.constants[o]; ok {
		u.fail(o.Pos(), "the index of a loop over functions is used in a way that Vergo does not follow: "+o.Name())
	}
	if u.values[o] != nil || u.pointees[o] != nil || u.names[o].isField() {
		u.fail(o.Pos(), "a parameter that always has the same value is used in a way that Vergo does not follow: "+o.Name())
	}
	if !within(u.node, o.Pos()) {
		u.fail(o.Pos(), "unsupported variable around a function literal: "+o.Name())
	}
	t := u.typ(o.Type(), o.Pos())
	if u.texts[o] != nil {
		t = byteSlice
	}
	if known := u.revealed[o]; known != nil {
		t = known
	}
	v := types.NewVar(o.Pos(), u.pkg.pkg, o.Name(), t)
	u.define(o, v)
	return v
}

// owns reports whether p is a variable of this copy.
func (u *copyUnit) owns(p *types.Var) bool { return u.origin[p] != nil || u.owned[p] }

func (u *copyUnit) tuple(t *types.Tuple) *types.Tuple {
	var out []*types.Var
	for v := range t.Variables() {
		out = append(out, u.variable(v))
	}
	return types.NewTuple(out...)
}

func (u *copyUnit) object(o types.Object) types.Object {
	switch o := o.(type) {
	case *types.Var:
		if u.around(o) {
			return u.variable(o)
		}
	case *types.Label:
		if u.labels[o] == nil {
			u.labels[o] = types.NewLabel(o.Pos(), u.pkg.pkg, o.Name())
		}
		return u.labels[o]
	case *types.TypeName:
		if len(u.subst) != 0 && within(u.decl, o.Pos()) {
			if _, param := o.Type().(*types.TypeParam); !param {
				u.fail(o.Pos(), "a type declared in a generic function")
			}
		}
	}
	return o
}

// retype gives the copy the type of the source.
func (u *copyUnit) retype(from, to ast.Expr) {
	if tv, ok := u.src.info.Types[from]; ok {
		tv.Type = u.typ(tv.Type, from.Pos())
		u.c.info.Types[to] = tv
	}
}

func (u *copyUnit) body(b *ast.BlockStmt) *ast.BlockStmt {
	return &ast.BlockStmt{Lbrace: b.Lbrace, List: u.block(b.List), Rbrace: b.Rbrace}
}

func (u *copyUnit) block(list []ast.Stmt) []ast.Stmt {
	if out := u.clone(list); out != nil {
		return out
	}
	out := []ast.Stmt{}
	for i := 0; i < len(list); i++ {
		done, n := u.mapStmts(list[i:])
		if n == 0 {
			done, n = u.filled(list[i:])
		}
		if n != 0 {
			out = append(out, done...)
			i += n - 1
			continue
		}
		s := list[i]
		done = u.stmt(s)
		out = append(out, done...)
		// Code after a decided "if f == nil { return }" may be about a function
		// that there is not. Go never runs it.
		if _, ok := s.(*ast.IfStmt); ok && len(done) == 1 && leaves(done[0]) {
			break
		}
	}
	return u.smallSteps(out)
}

// leaves reports whether s is a block that ends by leaving it.
func leaves(s ast.Stmt) bool {
	b, ok := s.(*ast.BlockStmt)
	if !ok || len(b.List) == 0 {
		return false
	}
	switch last := b.List[len(b.List)-1].(type) {
	case *ast.ReturnStmt, *ast.BranchStmt:
		return true
	default:
		return leaves(last)
	}
}

// perhaps runs f for code that may not run, or run more than once.
func (u *copyUnit) perhaps(f func()) {
	u.maybe++
	defer func() { u.maybe-- }()
	f()
}

// inner runs f for a statement that takes break, and continue if it is a loop.
func (u *copyUnit) inner(loop bool, f func()) {
	proceed, finish := u.proceed, u.finish
	defer func() { u.proceed, u.finish = proceed, finish }()
	u.finish = nil
	if loop {
		u.proceed = nil
		u.repeats++
		defer func() { u.repeats-- }()
	}
	u.perhaps(f)
}

// stmt copies a statement. Code that has to run before it comes first, see
// inline.go.
func (u *copyUnit) stmt(s ast.Stmt) []ast.Stmt {
	pending, roots, lists := u.pending, u.roots, u.lists
	defer func() { u.pending, u.roots, u.lists = pending, roots, lists }()
	u.pending, u.roots, u.lists = nil, evaluated(s), nil
	guards := u.c.outlines.guards
	before := append(u.chain(s), u.makePointers(s)...)
	if l, ok := s.(*ast.LabeledStmt); ok && u.c.lists && u.writesOutLoop(l.Stmt) {
		u.roots = evaluated(l.Stmt) // The copy has no label there.
	}
	out := u.plainStmt(s)
	if u.c.outlines.on && u.c.outlines.guards != guards {
		switch s.(type) {
		case *ast.IfStmt, *ast.SwitchStmt:
			out = u.outlineStmts(out, s, math.MaxInt)
		}
	}
	return slices.Concat(before, u.pending, out)
}

func (u *copyUnit) plainStmt(s ast.Stmt) (out []ast.Stmt) {
	one := func(s ast.Node) []ast.Stmt { return []ast.Stmt{s.(ast.Stmt)} }
	info := u.src.info
	if c := u.src.choice; c != nil && s == ast.Stmt(c.body) {
		return u.chosen()
	}
	if out, ok := u.declares(s); ok {
		return out
	}
	if out, ok := u.splitStmt(s); ok {
		return out
	}
	if out, ok := u.revealStmt(s); ok {
		return out
	}
	if out, ok := u.digestStmt(s); ok {
		return out
	}
	if out, ok := u.ownPointers(s); ok {
		return out
	}
	if u.secondName(s) {
		return nil
	}
	if out, ok := u.keepsElement(s); ok {
		return out
	}
	if out, ok := u.textStmt(s); ok {
		return out
	}
	if out := u.unlocked(s); out != nil {
		return one(out)
	}
	if out := u.sorted(s); out != nil {
		return one(out)
	}
	if out := u.reserved(s); out != nil {
		return one(out)
	}
	if out, ok := u.outsideStmt(s); ok {
		return out
	}
	if out, ok := u.splitIf(s); ok {
		return out
	}
	if out, ok := u.inlined(s); ok {
		return out
	}
	switch x := s.(type) {
	case *ast.AssignStmt:
		if out, ok := u.mapStmt(x); ok {
			return out
		}
		if out, ok := u.setFunctions(x); ok {
			return out
		}
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
			break
		}
		id, ok := ast.Unparen(x.Lhs[0]).(*ast.Ident)
		if !ok {
			break
		}
		if id.Name == "_" {
			var known *functionVar
			if t := info.TypeOf(x.Rhs[0]); isFunctionStruct(t) || isStructList(t) {
				known = u.followed(x.Rhs[0], true)
			} else if holdsFunctions(t) {
				known = u.knows(x.Rhs[0])
			}
			if known == nil {
				break
			}
			// Go evaluates what the functions keep, which can panic or change something.
			_, out := u.keep(known, x.Pos())
			return out
		}
		if o, ok := info.ObjectOf(id).(*types.Var); ok && x.Tok == token.DEFINE && u.followsStruct(o) {
			if known := u.followed(x.Rhs[0], true); known != nil {
				return u.remember(o, known, false, x.Pos())
			}
			break
		}
		if o, ok := info.ObjectOf(id).(*types.Var); ok && x.Tok == token.DEFINE {
			if out := u.declareTable(o, x.Rhs[0], x.Pos()); out != nil {
				return out
			}
		}
		if o, ok := info.ObjectOf(id).(*types.Var); ok && holdsFunctions(o.Type()) && u.around(o) {
			known, was := u.knows(x.Rhs[0]), u.known[o]
			if known == nil && was == nil {
				break
			}
			if known == nil {
				u.fail(x.Pos(), "Vergo cannot tell which function this is")
			}
			if x.Tok != token.DEFINE && isFunctionType(o.Type()) && was != nil && u.conditional(u.sites[o]) {
				u.assignedOnce(o, x.Pos())
				next, out := u.either(was.elements[0], known.elements[0], o.Type(), u.sites[o], x)
				u.known[o] = next
				return out
			}
			return u.remember(o, known, x.Tok != token.DEFINE, x.Pos())
		}
	case *ast.DeclStmt:
		decl, ok := x.Decl.(*ast.GenDecl)
		if !ok || decl.Tok != token.VAR || len(decl.Specs) != 1 {
			break
		}
		spec := decl.Specs[0].(*ast.ValueSpec)
		if len(spec.Names) != 1 {
			break
		}
		o, ok := info.Defs[spec.Names[0]].(*types.Var)
		if ok {
			var value ast.Expr
			if len(spec.Values) == 1 {
				value = spec.Values[0]
			}
			if out := u.declareTable(o, value, x.Pos()); out != nil {
				return out
			}
		}
		if ok && len(spec.Values) == 1 && u.followsStruct(o) {
			if known := u.followed(spec.Values[0], true); known != nil {
				return u.remember(o, known, false, x.Pos())
			}
			break
		}
		if ok && len(spec.Values) == 0 && u.followsStruct(o) {
			known := &functionVar{list: true, null: true}
			if !isStructList(o.Type()) {
				known = &functionVar{elements: []*functionValue{u.recordOf(o.Type(), nil, x.Pos(), true)}}
			}
			return u.remember(o, known, false, x.Pos())
		}
		if !ok || !holdsFunctions(o.Type()) {
			break
		}
		known := &functionVar{elements: []*functionValue{{}}}
		if isFunctionList(o.Type()) {
			known = &functionVar{list: true, null: true}
		}
		if len(spec.Values) == 1 {
			if known = u.knows(spec.Values[0]); known == nil {
				break
			}
		}
		return u.remember(o, known, false, x.Pos())
	case *ast.BlockStmt:
		return one(u.body(x))
	case *ast.IfStmt:
		var list []ast.Stmt
		if x.Init != nil {
			list = u.stmt(x.Init)
		}
		if yes, decided := u.decide(x.Cond); decided {
			if yes {
				list = append(list, u.body(x.Body))
			} else if x.Else != nil {
				list = append(list, u.stmt(x.Else)...)
			}
			return one(&ast.BlockStmt{Lbrace: x.Pos(), List: list, Rbrace: x.End()})
		}
		n := &ast.IfStmt{If: x.If}
		if len(list) == 1 {
			n.Init, list = list[0], nil
		}
		n.Cond = u.expr(x.Cond)
		if before := u.take(); len(before) != 0 {
			if n.Init != nil {
				list, n.Init = []ast.Stmt{n.Init}, nil
			}
			list = append(list, before...)
		}
		u.perhaps(func() {
			n.Body = u.body(x.Body)
			if x.Else != nil {
				n.Else = &ast.BlockStmt{Lbrace: x.Else.Pos(), List: u.stmt(x.Else), Rbrace: x.Else.End()}
				if list := n.Else.(*ast.BlockStmt).List; len(list) == 1 {
					n.Else = list[0]
				}
			}
		})
		if len(list) != 0 {
			return one(&ast.BlockStmt{Lbrace: x.Pos(), List: append(list, n), Rbrace: x.End()})
		}
		return one(n)
	case *ast.RangeStmt:
		if n := u.mapRange(x); n != nil {
			x = n
		}
		if out := u.anyOrder(x); out != nil {
			return out
		}
		if isFunctionList(info.TypeOf(x.X)) {
			return u.eachFunction(x, u.mustList(x.X), false)
		}
		if isStructList(info.TypeOf(x.X)) {
			if known := u.followed(x.X, true); known != nil && u.rangesOver(x) {
				return u.eachFunction(x, known, false)
			}
		}
		if list, back, _ := listIterator(info, x); list != nil {
			if known := u.list(list); known != nil && u.rangesOver(x) {
				return u.eachFunction(x, known, back)
			}
		}
		if isFunctionType(info.TypeOf(x.X)) && !u.isMapLoop(x) {
			if out := u.eachOutside(x, nil); out != nil {
				return out
			}
			return one(u.eachYield(x, nil))
		}
		u.inner(true, func() { out = one(u.generic(x)) })
		return out
	case *ast.ForStmt:
		if known, index, list, back := u.indexLoop(x); known != nil {
			if changesList(info, x.Body, list) {
				u.fail(x.Pos(), "a loop that changes the list of functions that it counts")
			}
			out := u.passes(x, x.Body, known, index, nil, back)
			if now := u.listVariable(list); now != nil && now != known && now.room != known.room {
				u.fail(x.Pos(), "a loop that changes the list of functions that it counts")
			}
			return out
		}
		u.inner(true, func() { out = one(u.generic(x)) })
		return out
	case *ast.ReturnStmt:
		if u.returns {
			return one(u.returned(x))
		}
		if len(u.gives) != 0 && !u.unfollowed {
			return one(u.giveTexts(x.Pos()))
		}
		if u.inside != nil && !u.unfollowed {
			return u.leaveWith(x)
		}
		if out := u.namesResults(x); out != nil {
			return one(out)
		}
	case *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
		if s, ok := x.(*ast.SwitchStmt); ok {
			if reads := u.outlined(s); reads != nil {
				return one(u.outline(s, reads))
			}
		}
		u.inner(false, func() { out = one(u.generic(x)) })
		return out
	case *ast.LabeledStmt:
		if u.writesOutLoop(x.Stmt) {
			u.loopLabel = info.Defs[x.Label]
			return u.plainStmt(x.Stmt)
		}
		if loop, ok := x.Stmt.(*ast.RangeStmt); ok && isFunctionType(info.TypeOf(loop.X)) && !u.isMapLoop(loop) {
			if out := u.eachOutside(loop, info.Defs[x.Label]); out != nil {
				return out
			}
			return one(u.eachYield(loop, info.Defs[x.Label]))
		}
		// Code after a label can run again.
		u.perhaps(func() {
			n := u.generic(&ast.LabeledStmt{Label: x.Label, Colon: x.Colon, Stmt: &ast.EmptyStmt{Semicolon: x.Colon}}).(*ast.LabeledStmt)
			list := u.stmt(x.Stmt)
			if len(list) != 1 {
				u.fail(x.Pos(), "a label on a statement about functions")
			}
			n.Stmt = list[0]
			out = one(n)
		})
		return out
	case *ast.BranchStmt:
		label := u.proceed
		if x.Tok == token.BREAK {
			label = u.finish
		}
		if x.Tok == token.GOTO {
			u.fail(x.Pos(), "goto beside function values")
		}
		if x.Label != nil {
			if to, ok := u.jumps[info.Uses[x.Label]]; ok {
				label = to.proceed
				if x.Tok == token.BREAK {
					label = to.finish
				}
				return one(&ast.BranchStmt{TokPos: x.TokPos, Tok: token.BREAK, Label: u.c.use(label, x.Pos())})
			}
		}
		if x.Label == nil && label != nil && x.Tok != token.FALLTHROUGH {
			return one(&ast.BranchStmt{TokPos: x.TokPos, Tok: token.BREAK, Label: u.c.use(label, x.Pos())})
		}
	case *ast.DeferStmt:
		if u.inside != nil && !u.unfollowed {
			u.fail(x.Pos(), "a defer statement in an iterator or a function literal that Vergo writes out")
		}
		return one(&ast.DeferStmt{Defer: x.Defer, Call: u.generic(x.Call).(*ast.CallExpr)})
	case *ast.GoStmt:
		return one(&ast.GoStmt{Go: x.Go, Call: u.generic(x.Call).(*ast.CallExpr)})
	}
	return one(u.generic(s))
}

// knows returns the functions that the right side of an assignment has, or nil.
func (u *copyUnit) knows(e ast.Expr) *functionVar {
	t := u.src.info.TypeOf(e)
	if isFunctionList(t) || isStructList(t) {
		return u.list(e)
	}
	if isFunctionMap(t) {
		return u.functionMap(e)
	}
	if v := u.value(e, true); v != nil {
		return &functionVar{elements: []*functionValue{v}}
	}
	return nil
}

// remember handles an assignment of known functions to o. The copy has no such
// variable, but it keeps what the functions keep.
func (u *copyUnit) remember(o *types.Var, known *functionVar, again bool, pos token.Pos) []ast.Stmt {
	if u.uses.assigned[o] > 1 {
		if again && u.conditional(u.sites[o]) {
			u.fail(pos, "a function variable that depends on a branch or a loop")
		}
		u.assignedOnce(o, pos)
	}
	kept, out := u.keep(known, pos)
	u.known[o] = kept
	if !again {
		u.sites[o] = u.declaredHere(pos)
		if known.list || isFunctionType(o.Type()) && u.uses.assigned[o] > 1 {
			out = append([]ast.Stmt{u.sites[o].later}, out...)
		}
	}
	return out
}

// assignedOnce refuses an assignment to a variable that a literal shares.
func (u *copyUnit) assignedOnce(o *types.Var, pos token.Pos) {
	if u.uses.captured[o] || u.uses.shared[o] {
		u.fail(pos, "a function literal uses a function variable that is assigned again")
	}
}

// declareTable declares a map of functions, or a struct that code adds functions
// to. It returns nil for any other variable.
func (u *copyUnit) declareTable(o *types.Var, e ast.Expr, pos token.Pos) []ast.Stmt {
	if isFunctionMap(o.Type()) && u.around(o) && u.uses.assigned[o] == 1 && !u.uses.shared[o] {
		known := zeroFunctions(o.Type())
		if e != nil {
			known = u.functionMap(e)
		}
		if known == nil {
			return nil
		}
		return u.remember(o, known, false, pos)
	}
	if u.followsStruct(o) {
		return nil
	}
	if !u.followsObject(o, e) {
		if u.c.lost == nil && objectType(o.Type()) != nil {
			u.c.lost = &copyError{pos: o.Pos(), msg: "a struct with functions that the code copies, stores, passes on or gets from elsewhere: " + o.Name()}
		}
		return nil
	}
	object, out := u.newObject(e, o.Type(), pos)
	u.objects[o] = object
	return out
}

// reassigned reports whether the variable v of the copy can get another value. It
// can be a variable of the code around a call that goes inline.
func (u *copyUnit) reassigned(v *types.Var) bool {
	for p := u; p != nil; p = p.inside {
		if o := p.origin[v]; o != nil && p.names[o] == nil {
			return p.uses.assigned[o] > 1
		}
	}
	return false
}

// keep evaluates what the functions keep now, for use later.
func (u *copyUnit) keep(known *functionVar, pos token.Pos) (*functionVar, []ast.Stmt) {
	var out []ast.Stmt
	// Go 1.26 and 1.27 compile "return f(func() { out = append(out, x) }), out"
	// wrongly if they inline f: the result then points to the stack.
	kept := known.rebuild(func(c capture) capture {
		if c.stable && (c.ref || c.from == nil || !u.reassigned(c.from)) {
			return c
		}
		v := types.NewVar(pos, u.pkg.pkg, captureName(c), c.typ)
		u.owned[v] = true
		out = append(out, &ast.AssignStmt{Lhs: []ast.Expr{u.c.definition(v)}, TokPos: pos, Tok: token.DEFINE, Rhs: []ast.Expr{c.expr()}})
		return u.captured(v)
	})
	kept.room = known.room
	return kept, out
}

// eachFunction writes out a loop over known functions.
func (u *copyUnit) eachFunction(x *ast.RangeStmt, known *functionVar, back bool) []ast.Stmt {
	info := u.src.info
	ident := func(e ast.Expr) types.Object {
		if e == nil {
			return nil
		}
		if id, ok := e.(*ast.Ident); ok && id.Name == "_" {
			return nil
		} else if ok && x.Tok == token.DEFINE {
			return info.Defs[id]
		}
		u.fail(e.Pos(), "a loop over functions that assigns to a variable from outside")
		return nil
	}
	index, element := ident(x.Key), ident(x.Value)
	if _, _, values := listIterator(info, x); values {
		index, element = nil, index
	}
	if index != nil && u.uses.assigned[index] > 1 || element != nil && u.uses.assigned[element] > 1 {
		u.fail(x.Pos(), "a loop over functions that assigns to its own variables")
	}
	return u.passes(x, x.Body, known, index, element, back)
}

// passes writes out the loop x with this body over known functions. The loop can
// declare variables for the index and the element.
func (u *copyUnit) passes(x ast.Stmt, loop *ast.BlockStmt, known *functionVar, index, element types.Object, back bool) []ast.Stmt {
	if len(known.elements) > maxListLoop {
		u.fail(x.Pos(), "a loop over too many functions")
	}
	listed := known
	known, out := u.keep(known, x.Pos())
	// A continue or break becomes a break out of a switch with one case.
	label := u.loopLabel
	u.loopLabel = nil
	jumps := leavesLoop(loop) || label != nil
	proceed, finish := u.proceed, u.finish
	defer func() { u.proceed, u.finish = proceed, finish }()
	once := func(list []ast.Stmt, label *types.Label) ast.Stmt { return u.c.once(list, label, x) }
	u.finish = nil
	if jumps {
		u.maybe++
		defer func() { u.maybe-- }()
		u.finish = types.NewLabel(x.Pos(), u.pkg.pkg, "finish")
	}
	// The index is a variable if it depends on which elements are there.
	var count *types.Var
	if index != nil && known.guarded() {
		count = u.own(types.NewVar(x.Pos(), u.pkg.pkg, "count", types.Typ[types.Int]))
		first := u.c.number(0, x.Pos())
		if back {
			first = u.c.binary(u.size(known, x.Pos()), token.SUB, u.c.number(1, x.Pos()), types.Typ[types.Int], x.Pos())
		}
		out = append(out, u.c.assignment(count, first, token.DEFINE, x.Pos()))
	}
	branches := 0
	var list []ast.Stmt
	for n := range known.elements {
		i := n
		if back {
			i = len(known.elements) - 1 - n
		}
		e := known.elements[i]
		u.c.passes++
		u.proceed = nil
		if jumps {
			u.proceed = types.NewLabel(x.Pos(), u.pkg.pkg, "proceed")
		}
		if label != nil {
			u.jumps[label] = loopLabels{u.proceed, u.finish}
		}
		if count != nil {
			u.positions[index] = &listPosition{i, listed}
		} else if index != nil {
			u.constants[index] = int64(i)
		}
		if element != nil {
			u.known[element] = &functionVar{elements: []*functionValue{e}}
		}
		// Each pass has its own variables and labels.
		maps.DeleteFunc(u.vars, func(o types.Object, _ *types.Var) bool { return within(loop, o.Pos()) || o == index })
		maps.DeleteFunc(u.labels, func(o types.Object, _ *types.Label) bool { return within(loop, o.Pos()) })
		if n > 0 {
			u.outlives(loop)
		}
		there := u.present(known, i, x.Pos())
		if there != nil {
			u.maybe++
		}
		pass := u.body(loop)
		if there != nil {
			u.maybe--
		}
		if count != nil {
			op := token.ADD
			if back {
				op = token.SUB
			}
			p := u.variable(index.(*types.Var))
			next := u.c.binary(u.c.use(count, x.Pos()), op, u.c.number(1, x.Pos()), types.Typ[types.Int], x.Pos())
			pass.List = slices.Concat([]ast.Stmt{u.c.assignment(p, u.c.use(count, x.Pos()), token.DEFINE, x.Pos()), u.c.assignment(count, next, token.ASSIGN, x.Pos())}, pass.List)
		}
		one := u.when(there, pass)
		if jumps {
			one = u.when(there, once([]ast.Stmt{pass}, u.proceed))
		}
		if there != nil || hasBranch(pass) {
			branches++
			u.c.outlines.long = u.c.outlines.long || branches > maxPlainPasses
		}
		if u.c.outlines.on && (there != nil || hasBranch(pass)) {
			list = append(list, u.outlinePass(one, x)...)
		} else {
			list = append(list, one)
		}
	}
	if jumps {
		return append(out, once(list, u.finish))
	}
	return append(out, list...)
}

// hasBranch reports whether code goes different ways.
func hasBranch(code ast.Node) bool {
	found := false
	ast.Inspect(code, func(n ast.Node) bool {
		switch n.(type) {
		case *ast.IfStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt:
			found = true
		}
		return !found
	})
	return found
}

// when runs s if the condition holds. Without a condition it always does.
func (u *copyUnit) when(cond ast.Expr, s ast.Stmt) ast.Stmt {
	if cond == nil {
		return s
	}
	return &ast.IfStmt{If: s.Pos(), Cond: cond, Body: &ast.BlockStmt{Lbrace: s.Pos(), List: []ast.Stmt{s}, Rbrace: s.End()}}
}

// once runs list. A break with the label leaves it.
func (c *copier) once(list []ast.Stmt, label *types.Label, at ast.Node) ast.Stmt {
	body := &ast.CaseClause{Case: at.Pos(), Colon: at.Pos(), Body: list}
	return &ast.LabeledStmt{Label: c.definition(label), Colon: at.Pos(), Stmt: &ast.SwitchStmt{
		Switch: at.Pos(), Body: &ast.BlockStmt{Lbrace: at.Pos(), List: []ast.Stmt{body}, Rbrace: at.End()},
	}}
}

// outlives refuses a function from an earlier pass of the loop x if it uses a
// variable of that pass in the shared struct. The next pass would set it again.
func (u *copyUnit) outlives(loop *ast.BlockStmt) {
	var used func(*functionVar) types.Object
	used = func(known *functionVar) types.Object {
		for _, e := range known.elements {
			if e.code == nil {
				continue
			}
			for _, f := range e.code.free {
				if f.known != nil {
					if o := used(f.known); o != nil {
						return o
					}
				}
				for _, o := range f.fields {
					if within(loop, o.Pos()) {
						return o
					}
				}
			}
		}
		return nil
	}
	var first types.Object
	for o, known := range u.known {
		if within(loop, o.Pos()) {
			continue
		}
		if v := used(known); v != nil && (first == nil || v.Pos() < first.Pos()) {
			first = v
		}
	}
	if first != nil {
		u.fail(first.Pos(), "a function literal is kept after the pass of a loop over functions that made it, and uses "+first.Name()+", which each pass declares again")
	}
}

// leavesLoop finds a break or continue for the loop with this body.
func leavesLoop(body ast.Node) bool {
	found := false
	var visit func(n ast.Node, loop, other bool)
	visit = func(root ast.Node, loop, other bool) {
		ast.Inspect(root, func(n ast.Node) bool {
			if n == root {
				return true
			}
			switch x := n.(type) {
			case *ast.FuncLit:
				return false
			case *ast.ForStmt, *ast.RangeStmt:
				visit(n, true, true)
				return false
			case *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt:
				visit(n, loop, true)
				return false
			case *ast.BranchStmt:
				found = found || x.Tok == token.CONTINUE && !loop || x.Tok == token.BREAK && !other
			}
			return true
		})
	}
	visit(body, false, false)
	return found
}

// decide evaluates a condition that depends only on which functions are known.
func (u *copyUnit) decide(e ast.Expr) (value, ok bool) {
	if len(u.values) != 0 {
		if v := u.constantBool(e); v != nil {
			return constant.BoolVal(v), true
		}
	}
	if value, ok = u.knownTruth(e); ok {
		return value, true
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.SelectorExpr:
		if v := u.recordAt(x.X); v != nil && u.src.info.Selections[x] != nil {
			if _, c := v.field(x.Sel.Name); c != nil && c.stable && c.from == nil {
				if v := u.c.info.Types[c.expr()].Value; v != nil && v.Kind() == constant.Bool {
					return constant.BoolVal(v), true
				}
			}
		}
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			value, ok = u.decide(x.X)
			return !value, ok
		}
	case *ast.BinaryExpr:
		switch x.Op {
		case token.LAND, token.LOR:
			stop := x.Op == token.LOR
			a, ok := u.decide(x.X)
			if ok && a == stop {
				return a, true
			}
			b, other := u.decide(x.Y)
			return b, ok && other
		case token.EQL, token.NEQ:
			equal := x.Op == token.EQL
			for _, pair := range [][2]ast.Expr{{x.X, x.Y}, {x.Y, x.X}} {
				id, ok := ast.Unparen(pair[1]).(*ast.Ident)
				if other, isIdent := ast.Unparen(pair[0]).(*ast.Ident); ok && isIdent && (u.parts[u.src.info.Uses[other]] != nil || u.pointees[u.src.info.Uses[other]] != nil) && u.src.info.Types[id].IsNil() {
					return !equal, true
				}
				if other := ast.Unparen(pair[0]); ok && u.src.info.Types[id].IsNil() && u.objectAt(other) != nil {
					return !equal, true
				}
				if other := ast.Unparen(pair[0]); ok && u.src.info.Types[id].IsNil() && isPointerType(u.src.info.TypeOf(other)) && u.recordAt(other) != nil {
					return !equal, true // the receiver of a method
				}
				if t := u.src.info.TypeOf(pair[0]); !ok || !holdsFunctions(t) && !isStructList(t) && !isFunctionMap(t) {
					continue
				}
				if _, null := u.src.info.Uses[id].(*types.Nil); !null {
					continue
				}
				if x, ok := ast.Unparen(pair[0]).(*ast.SelectorExpr); ok {
					if known := u.holds(x); known != nil {
						null, ok := known.isNil()
						return ok && null == equal, ok
					}
				}
				if x, ok := ast.Unparen(pair[0]).(*ast.CallExpr); ok && u.pure(x, false) && u.madeByLiteral(x) {
					return !equal, true
				}
				if x, ok := ast.Unparen(pair[0]).(*ast.Ident); ok {
					if known := u.holds(x); known != nil {
						null, ok := known.isNil()
						return ok && null == equal, ok
					}
				}
			}
		}
		if !compares(x.Op) || !types.Identical(u.src.info.TypeOf(x.X), types.Typ[types.Int]) {
			break
		}
		// Such as len(fs) > 0, or i == len(fs)-1 in a loop that is written out.
		if a, ok := u.index(x.X); ok {
			if b, ok := u.index(x.Y); ok {
				return constant.Compare(constant.MakeInt64(a), x.Op, constant.MakeInt64(b)), true
			}
		}
	}
	return false, false
}

func compares(op token.Token) bool {
	switch op {
	case token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
		return true
	}
	return false
}

func (u *copyUnit) length(e ast.Expr) (int64, bool) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok || len(c.Args) != 1 {
		return 0, false
	}
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return 0, false
	}
	if b, ok := u.src.info.Uses[id].(*types.Builtin); !ok || b.Name() != "len" {
		return 0, false
	}
	known := u.listVariable(c.Args[0])
	if known == nil || known.guarded() {
		return 0, false
	}
	return int64(len(known.elements)), true
}

func (u *copyUnit) expr(e ast.Expr) ast.Expr { return u.copied(e).(ast.Expr) }

func (u *copyUnit) copied(n ast.Node) ast.Node {
	if e, ok := n.(ast.Expr); ok && u.targets[e] != nil {
		return u.addressOf(u.targets[e], e.Pos()).expr()
	}
	switch x := n.(type) {
	case ast.Stmt:
		if b, ok := x.(*ast.BlockStmt); ok {
			return u.body(b)
		}
		list := u.stmt(x)
		if len(list) != 1 {
			u.fail(x.Pos(), "a statement about functions in this place")
		}
		return list[0]
	case *ast.Ident:
		return u.ident(x)
	case *ast.IndexExpr:
		if i := u.elements[x]; i != nil {
			return u.c.use(u.variable(u.src.info.Uses[i].(*types.Var)), x.Pos())
		}
	case *ast.SelectorExpr:
		if e := u.splitField(x); e != nil {
			return e
		}
		if e := u.pointeeField(x); e != nil {
			return e
		}
		if e := u.valueField(x); e != nil {
			return e
		}
	case *ast.StarExpr:
		if id, ok := ast.Unparen(x.X).(*ast.Ident); ok && u.pointees[u.src.info.Uses[id]] != nil {
			n := u.c.use(u.pointees[u.src.info.Uses[id]], x.Pos())
			u.retype(x, n)
			return n
		}
	case *ast.BinaryExpr:
		if e := u.textExpr(x); e != nil {
			return e
		}
		if v, ok := u.decide(x); ok {
			return u.boolean(v, x)
		}
		if e := u.nilTest(x); e != nil {
			return e
		}
		if x.Op == token.LAND || x.Op == token.LOR {
			// decide would have settled the other case.
			if _, ok := u.decide(x.X); ok {
				return u.expr(x.Y)
			}
		}
	case *ast.UnaryExpr:
		if v, ok := u.decide(x); ok {
			return u.boolean(v, x)
		}
	case *ast.TypeAssertExpr:
		if e := u.revealedAssert(x); e != nil {
			return e
		}
	case *ast.SliceExpr:
		if e := u.digestExpr(x); e != nil {
			return e
		}
	case *ast.CallExpr:
		if e := u.digestExpr(x); e != nil {
			return e
		}
		if e := u.hexExpr(x); e != nil {
			return e
		}
		if e := u.base64Expr(x); e != nil {
			return e
		}
		if e := u.textExpr(x); e != nil {
			return e
		}
		if e := u.runeCall(x); e != nil {
			return e
		}
		if n, ok := u.length(x); ok {
			return u.c.constant(constant.MakeInt64(n), types.Typ[types.Int], x.Pos())
		}
		if e := u.dynamicLength(x); e != nil {
			return e
		}
		if v := u.constantLength(x); v != nil {
			return u.c.constant(v, types.Typ[types.Int], x.Pos())
		}
		if u.src.info.Types[x.Fun].IsType() {
			break
		}
		if out := u.choose(x); out != nil {
			return out
		}
		if out := u.mapExpr(x); out != nil {
			return out
		}
		if out := u.readAll(x); out != nil {
			return out
		}
		if out := u.outsideExpr(x); out != nil {
			return out
		}
		if out := u.inTables(x); out != nil {
			return out
		}
		if out := u.setSearch(x); out != nil {
			return out
		}
		if out := u.copyExpr(x); out != nil {
			return out
		}
		// Looking up a method can already inline calls in its receiver.
		// If the call stays as written, generic visits the receiver again.
		// Discard the speculative statements so each call runs just once.
		pending := len(u.pending)
		if v := u.value(x.Fun, false); v != nil {
			plain := v.code != nil && v.code.fn != nil && v.object == nil && !takesFunctions(v.code.sig)
			if plain && staticFunction(u.src.info, callee(x)) == v.code.fn && !u.c.instantiates(v.code) && !u.copies(v.code.fn) && !u.lends(v, x) && !u.reveals(v, x) && !u.lendsSeveral(v, x) {
				if !u.c.more.flat || !u.lendsLocal(v, x) {
					u.pending = u.pending[:pending]
					break // Nothing changes.
				}
				if u.c.stays = true; !u.c.more.calls {
					u.pending = u.pending[:pending]
					break // Another copy has the code here, see lastRoot.
				}
			}
			if u.mustInline(v, x) {
				return u.inlineCall(v, x)
			}
			out := u.call(v, x)
			if v.reads != nil && v.reads.version != v.version {
				u.fail(x.Pos(), "a call whose arguments change its struct with functions")
			}
			return out
		}
	case *ast.FuncLit:
		// A literal that Vergo does not follow stays where it is.
		var out ast.Node
		proceed, finish := u.proceed, u.finish
		unfollowed := u.unfollowed
		u.proceed, u.finish, u.unfollowed = nil, nil, true
		u.repeats++
		u.perhaps(func() { out = u.generic(x) })
		u.repeats--
		u.proceed, u.finish, u.unfollowed = proceed, finish, unfollowed
		return out
	}
	return u.generic(n)
}

func callee(c *ast.CallExpr) ast.Expr {
	fun := ast.Unparen(c.Fun)
	switch x := fun.(type) {
	case *ast.IndexExpr:
		return x.X
	case *ast.IndexListExpr:
		return x.X
	}
	return fun
}

func (u *copyUnit) boolean(v bool, from ast.Expr) ast.Expr {
	e := u.c.constant(constant.MakeBool(v), types.Typ[types.Bool], from.Pos())
	return e
}

func (u *copyUnit) ident(id *ast.Ident) ast.Expr {
	info := u.src.info
	n := &ast.Ident{NamePos: id.NamePos, Name: id.Name}
	u.retype(id, n)
	if o := info.Defs[id]; o != nil {
		u.c.info.Defs[n] = u.object(o)
		return n
	}
	o := info.Uses[id]
	if o == nil {
		return n
	}
	if u.splits[o] != nil {
		return u.splitWhole(o, id.Pos())
	}
	if u.canceled[o] {
		u.fail(id.Pos(), "a cancel function that is used for more than a call: "+id.Name)
	}
	if u.timers[o] {
		u.fail(id.Pos(), "a timer that is used for more than a select: "+id.Name)
	}
	if u.known[o] != nil {
		u.failBecause(id.Pos(), unfollowedUse+id.Name, errFunctionUse)
	}
	if u.objects[o] != nil {
		u.fail(id.Pos(), "a struct with functions is used in a way that Vergo does not follow: "+id.Name)
	}
	if p := u.pointees[o]; p != nil {
		return u.addressOf(p, id.Pos()).expr()
	}
	if v := u.values[o]; v != nil {
		return u.c.constant(v.Value, v.Type, id.Pos())
	}
	if name := u.names[o]; name.isField() {
		return name.path(id.Pos())
	}
	if i, ok := u.constants[o]; ok {
		return u.c.constant(constant.MakeInt64(i), types.Typ[types.Int], id.Pos())
	}
	if u.missing[o] {
		u.fail(id.Pos(), id.Name+" holds nil, because a type assertion fails")
	}
	if t := u.revealed[o]; t != nil {
		if p := u.refs[o]; p != nil {
			return u.c.star(u.c.use(p, id.Pos()), t, id.Pos())
		}
		if u.parts[o] == nil && u.states[o].state == nil {
			return u.c.use(u.variable(o.(*types.Var)), id.Pos())
		}
	}
	if u.states[o].state != nil {
		return u.load(o, id.Pos())
	}
	if p := u.parts[o]; p != nil {
		return u.c.partPointer(p, id.Pos())
	}
	if p := u.refs[o]; p != nil {
		e := u.c.star(u.c.use(p, id.Pos()), derefType(p.Type()), id.Pos())
		u.retype(id, e)
		return e
	}
	u.c.info.Uses[n] = u.object(o)
	if inst, ok := info.Instances[id]; ok {
		targs := u.typeArguments(id)
		u.c.info.Instances[n] = types.Instance{TypeArgs: typeList(targs), Type: u.typ(inst.Type, id.Pos())}
	}
	return n
}

var nodeType = reflect.TypeFor[ast.Node]()

// generic copies a node and what is below it.
func (u *copyUnit) generic(from ast.Node) ast.Node {
	old := reflect.ValueOf(from).Elem()
	out := reflect.New(old.Type())
	for i := range old.NumField() {
		f, to := old.Field(i), out.Elem().Field(i)
		switch {
		case f.Type() == reflect.TypeFor[*ast.CommentGroup]() || f.Type() == reflect.TypeFor[*ast.Object]():
		case f.Type() == reflect.TypeFor[[]ast.Stmt]():
			to.Set(reflect.ValueOf(u.block(f.Interface().([]ast.Stmt))))
		case f.Kind() == reflect.Slice && f.Type().Elem().Implements(nodeType):
			if f.IsNil() {
				continue
			}
			list := reflect.MakeSlice(f.Type(), 0, f.Len())
			for j := range f.Len() {
				list = reflect.Append(list, reflect.ValueOf(u.copied(f.Index(j).Interface().(ast.Node))))
			}
			to.Set(list)
		case f.Type().Implements(nodeType):
			if !f.IsNil() {
				to.Set(reflect.ValueOf(u.copied(f.Interface().(ast.Node))))
			}
		default:
			to.Set(f)
		}
	}
	n := out.Interface().(ast.Node)
	info := u.src.info
	if e, ok := from.(ast.Expr); ok {
		u.retype(e, n.(ast.Expr))
	}
	if o := info.Implicits[from]; o != nil {
		u.c.info.Implicits[n] = u.object(o)
	}
	if s, ok := from.(*ast.SelectorExpr); ok {
		if sel := info.Selections[s]; sel != nil {
			u.c.info.Selections[n.(*ast.SelectorExpr)] = u.selection(sel, s.Pos())
		}
	}
	return n
}

func (u *copyUnit) selection(sel *types.Selection, pos token.Pos) *types.Selection {
	recv := u.typ(sel.Recv(), pos)
	if types.Identical(recv, sel.Recv()) {
		return sel
	}
	if sel.Kind() == types.MethodVal {
		for _, t := range []types.Type{recv, types.NewPointer(recv)} {
			if m := types.NewMethodSet(t).Lookup(sel.Obj().Pkg(), sel.Obj().Name()); m != nil && types.Identical(t, recv) {
				return m
			}
		}
	}
	if field, ok := sel.Obj().(*types.Var); ok {
		return u.c.fieldOf(recv, field, sel.Index(), pos)
	}
	u.fail(pos, "unsupported generic method "+sel.Obj().Name())
	return nil
}
