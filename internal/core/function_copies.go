package core

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// Go code passes functions on as values, as in decode(r.ReadByte) or
// New(name, WithRegion("x")). When every such value is known, this file makes a
// copy of each function involved that needs no function values:
//
//   - A parameter that holds a function becomes parameters for the variables
//     that the function keeps, such as r and "x".
//   - A call of that parameter becomes a call of the function that it holds. A
//     function literal becomes a function of its own.
//   - A loop over a known list of functions is written out.
//
// The copies are made from typed syntax, so names cannot clash and positions
// stay those of the source. The SSA builder then builds them like any other Go
// code, in packages of their own, and nothing after that knows about copies.

// maxListLoop bounds how often the body of a loop over functions is copied, and
// maxFunctionCopies the copies for one root.
const (
	maxListLoop       = 32
	maxFunctionCopies = 256
)

type copier struct {
	table     *sourceTable
	fset      *token.FileSet
	info      *types.Info
	packages  map[*types.Package]*copyPackage
	order     []*copyPackage
	codes     map[string]*functionCode
	literals  map[literalKey]*functionCode
	copies    map[string]*functionCopy
	types     typeutil.Map // see typeKey
	choices   map[fieldChoice]*types.Selection
	count     int
	passes    int // counts the passes of loops that are written out
	choosers  map[string]*types.Func
	more      moreCopies
	generic   bool                     // also copy generic functions, see generic_copies.go
	templates map[string]*textTemplate // see text_builders.go
	runes     *types.Package           // see text_runes.go
	element   token.Pos                // the first call that gets a pointer to an element
	refused   *copyError               // why it does not follow a pointer to an element
	variable  types.TypeAndValue       // see addressable
	unlocked  map[*types.Func]bool     // the functions that checkLocks accepts
	reserves  token.Pos                // a statement that reserved replaced, see reserved_capacity.go
	unknown   bool                     // Code from outside has a model, see outside_code.go.
	shares    bool                     // Literals for such code share the variables around them.
	sharing   bool                     // Literals could share them, whatever shares says.
	tables    map[*types.Var]*functionVar
	lost      *copyError // a struct with functions that the copy does not follow
	outlines  outlineSites
	readers   map[*types.Func]bool    // see readsOnly
	variables map[string]bool         // the package variables in tables
	changes   func(*types.Var) string // says what can change a package variable
	reads     []string                // variables of Go's library, see elementCalls
	locks     bool                    // The copy leaves out calls of Lock and Unlock, see locks.go.
	slices    bool                    // The copy has code of slice_sources.go.
	stays     bool                    // An expression calls a function that changes a local struct.
	small     bool                    // It moves code to functions of its own, see long_branches.go.
	lists     bool                    // It follows calls that return lists of functions, see returned_lists.go.
}

// copyPackage holds the copies of functions of one package.
type copyPackage struct {
	hexText     *types.Func            // see hex_text.go
	base64Texts map[string]*types.Func // by encoding, see base64_text.go
	pkg         *types.Package
	files       []*ast.File
	names       map[string]int
}

// copyError explains why there is no copy.
type copyError struct {
	cause   error
	pos     token.Pos
	msg     string
	feature Feature // FeatureClosure if empty
}

// specialized returns a copy of f that neither takes nor makes function
// values. It returns nil without an error if f has nothing to do with them. If
// generic is set, the copy has no type parameters and calls no generic function
// either, and args are the type arguments of f.
//
// If outlines is set, branches of the copies are in functions of their own, see
// outlined_code.go.
//
// about says what the copies do with pointers to elements of a slice.
func (g *graph) specialized(f *ssa.Function, generic bool, more moreCopies, args []types.Type, outlines bool) (out *ssa.Function, about elementCalls, err error) {
	obj, ok := f.Object().(*types.Func)
	if !ok || g.errors.sources == nil || f.Parent() != nil || f.Synthetic != "" || !generic && len(typeParameters(obj)) != 0 {
		return nil, about, nil
	}
	table := g.errors.sources
	src, decl := table.declaration(obj)
	if decl == nil || !table.needsCopy(obj, generic) && !more.help(table.reason(obj)) && !more.owned && !(g.small && table.reason(obj).branches) && !(g.unknown != nil && table.reason(obj).contexts) {
		return nil, about, nil
	}
	var unlocked map[*types.Func]bool
	if table.reason(obj).locks {
		if unlocked, err = checkLocks(f, g.code()); err != nil {
			return nil, about, err
		}
	}
	c := &copier{
		unlocked: unlocked, outlines: outlineSites{on: outlines},
		unknown: g.unknown != nil, shares: more.shares, lists: g.lists, small: g.small,
		table: table, fset: f.Prog.Fset, generic: generic, more: more,
		info:     newInfo(),
		packages: map[*types.Package]*copyPackage{}, codes: map[string]*functionCode{},
		literals: map[literalKey]*functionCode{}, copies: map[string]*functionCopy{}, choosers: map[string]*types.Func{}, choices: map[fieldChoice]*types.Selection{},
		tables: map[*types.Var]*functionVar{}, readers: map[*types.Func]bool{}, variables: map[string]bool{}, changes: func(o *types.Var) string { return g.changes(f.Prog, o) },
	}
	explain := func(problem copyError) *instructionError {
		return &instructionError{position: f.Prog.Fset.PositionFor(problem.pos, false), code: "unsupported_operation", message: problem.msg, cause: problem.cause, feature: cmp.Or(problem.feature, FeatureClosure)}
	}
	defer func() {
		about.locks, about.slices, about.reserves, about.shares = c.locks, c.slices, c.reserves, c.sharing
		about.stays = c.stays
		about.large, about.reads = c.outlines.wanted(), c.reads
		about.variables = slices.Sorted(maps.Keys(c.variables))
		if about.first = c.element; c.refused != nil {
			about.refused = explain(*c.refused)
			about.refused.feature = FeatureSlice
		}
	}()
	defer func() {
		if r := recover(); r != nil {
			problem, ok := r.(copyError)
			if !ok {
				panic(r)
			}
			if c.lost != nil && problem.cause == errFunctionUse {
				problem = *c.lost // It is the reason why a method does not know a function.
			}
			out, err = nil, explain(problem)
		}
	}()
	root := c.root(src, decl, obj, args)
	if g.printer == nil {
		g.printer, g.failed = &copyPrinter{}, map[copyPrint]failedCopy{}
	}
	if about.print = g.printer.print(c); !c.outlines.wanted() {
		if known, ok := g.failed[about.print]; ok {
			about.failed = known.err
			return known.fn, about, nil
		}
	}
	for _, p := range c.order {
		f.Prog.CreatePackage(p.pkg, p.files, c.info, false)
	}
	g.errors.code.own.copies = append(g.errors.code.own.copies, func() { c.release(f.Prog) })
	for _, p := range c.order {
		if !builds(f.Prog.Package(p.pkg)) {
			// Report what stopped the original.
			return nil, about, nil
		}
	}
	return f.Prog.FuncValue(root), about, nil
}

// release drops the bodies of the copies. A program keeps every package that was
// ever created in it, and a scan makes copies for thousands of roots.
func (c *copier) release(prog *ssa.Program) {
	for _, p := range c.order {
		dropBodies(prog, c.info, p.files)
	}
	*c.info = types.Info{} // The builder may still have the pointer.
}

// dropBodies drops the bodies of the functions in files, and in info.
func dropBodies(prog *ssa.Program, info *types.Info, files []*ast.File) {
	for _, file := range files {
		for _, d := range file.Decls {
			decl, ok := d.(*ast.FuncDecl)
			if !ok {
				continue
			}
			if obj, ok := info.Defs[decl.Name].(*types.Func); ok {
				if f := prog.FuncValue(obj); f != nil {
					dropBody(f)
				}
			}
			decl.Body = nil
		}
	}
}

func dropBody(f *ssa.Function) {
	for _, inner := range f.AnonFuncs {
		dropBody(inner)
	}
	f.AnonFuncs, f.Blocks, f.Locals, f.Recover = nil, nil, nil, nil
}

// builds reports whether p has a complete body for each function. The builder
// panics if a copy is not valid Go.
func builds(p *ssa.Package) (ok bool) {
	defer func() { ok = recover() == nil }()
	p.Build()
	return true
}

func (c *copier) packageOf(p *types.Package) *copyPackage {
	out := c.packages[p]
	if out == nil {
		out = &copyPackage{pkg: types.NewPackage(p.Path(), p.Name()), names: map[string]int{}}
		c.packages[p] = out
		c.order = append(c.order, out)
	}
	return out
}

// add declares a copy in p.
func (c *copier) add(p *copyPackage, src *packageSource, from *ast.FuncDecl, decl *ast.FuncDecl) {
	file := &ast.File{Name: ast.NewIdent(p.pkg.Name()), Decls: []ast.Decl{decl}}
	if old := src.files[from]; old != nil {
		c.info.FileVersions[file] = src.info.FileVersions[old]
	}
	p.files = append(p.files, file)
}

// root copies the function under proof. It keeps its name, receiver and
// parameters.
func (c *copier) root(src *packageSource, decl *ast.FuncDecl, obj *types.Func, args []types.Type) *types.Func {
	p := c.packageOf(obj.Pkg())
	p.names[obj.Name()]++
	u := &copyUnit{c: c, src: src, decl: decl, node: decl, pkg: p, name: obj.Name(), subst: substitution(typeParameters(obj), args)}
	u.start()
	if c.more.inputs {
		u.inputs = src.ownInputs(decl)
	}
	old := obj.Signature()
	var recv *types.Var
	if old.Recv() != nil {
		recv = u.variable(old.Recv())
	}
	sig := types.NewSignatureType(recv, nil, nil, u.tuple(old.Params()), u.tuple(old.Results()), old.Variadic())
	fn := types.NewFunc(obj.Pos(), p.pkg, obj.Name(), sig)
	header := *decl.Type
	header.TypeParams = nil // The copy is for one choice of types.
	out := &ast.FuncDecl{Name: c.definition(fn), Type: u.copied(&header).(*ast.FuncType)}
	if decl.Recv != nil {
		out.Recv = u.copied(decl.Recv).(*ast.FieldList)
	}
	var lists []ast.Stmt
	if c.more.owned {
		lists = u.ownLists(obj)
	}
	out.Body = u.whole(decl.Body)
	out.Body.List = append(lists, out.Body.List...)
	u.mark(out)
	c.add(p, src, decl, out)
	return fn
}

func (c *copier) definition(o types.Object) *ast.Ident {
	id := &ast.Ident{NamePos: o.Pos(), Name: o.Name()}
	c.info.Defs[id] = o
	return id
}

// use refers to a variable or a function.
func (c *copier) use(o types.Object, pos token.Pos) *ast.Ident {
	id := &ast.Ident{NamePos: pos, Name: o.Name()}
	c.info.Uses[id] = o
	c.info.Types[id] = types.TypeAndValue{Type: o.Type()}
	return id
}

func (c *copier) unary(op token.Token, x ast.Expr, t types.Type, pos token.Pos) ast.Expr {
	e := &ast.UnaryExpr{OpPos: pos, Op: op, X: x}
	c.info.Types[e] = types.TypeAndValue{Type: t}
	return e
}

func (c *copier) star(x ast.Expr, t types.Type, pos token.Pos) ast.Expr {
	e := &ast.StarExpr{Star: pos, X: x}
	c.info.Types[e] = types.TypeAndValue{Type: t}
	return e
}

func (c *copier) constant(v constant.Value, t types.Type, pos token.Pos) ast.Expr {
	e := &ast.BasicLit{ValuePos: pos, Kind: token.INT, Value: v.ExactString()}
	c.info.Types[e] = types.TypeAndValue{Type: t, Value: v}
	return e
}

// functionCode is what a function value runs: a declared function or method,
// or a literal in one copy of the function around it.
type functionCode struct {
	id   int
	src  *packageSource
	decl *ast.FuncDecl // around or equal to the code, nil without Go source
	name string

	fn     *types.Func  // the declared function or method, or nil
	targs  []types.Type // its type arguments, or those of its receiver
	subst  map[*types.TypeParam]types.Type
	recv   types.Type   // the type of the receiver that a method value keeps
	lit    *ast.FuncLit // the literal, or nil
	unit   *copyUnit    // the copy with the literal
	free   []freeVar    // what the literal keeps, in the order of the captures
	sig    *types.Signature
	keeps  int             // the number of captures
	record []recordField   // for a struct with functions, see function_fields.go
	parts  bool            // a method whose receiver is such a struct, which free then has
	loop   *loopBody       // the body of a loop over an iterator, which has no other field
	choice *functionChoice // what a key finds in a map, see function_tables.go
	// elements are the reads of the two elements that a comparison gets as
	// parameters in place of their indexes. See sorts.go.
	elements map[*ast.IndexExpr]*ast.Ident
}

type literalKey struct {
	unit *copyUnit
	lit  *ast.FuncLit
	held bool
	// known are the functions in the variables around the literal.
	known string
}

// freeVar is a variable that a literal uses from around it.
type freeVar struct {
	from   types.Object
	byRef  bool
	known  *functionVar        // its functions, whose captures the literal then keeps
	state  *sharedState        // the struct with the variable, whose address the literal keeps
	split  bool                // It has a variable for each field, see split_structs.go.
	points bool                // It always has the address of the same variable, see inline.go.
	value  *types.TypeAndValue // the constant that it always has, see inline.go
	// fields are the variables in the struct that the literal uses.
	fields []types.Object
}

// functionValue is a known function and what it keeps. Without code it is nil.
type functionValue struct {
	code     *functionCode
	captures []capture
	// object is the struct whose method this is, if the copy keeps the struct in
	// parts and the method can change it. See function_objects.go.
	object *functionObject
	// reads is the struct that a method got the parts of, when it had this version.
	reads   *functionObject
	version int
}

// capture is a value that a function keeps. The expression of a stable capture
// has no effects and gives the same value anywhere in the copy, so it can be
// repeated. Any other expression must be used once.
type capture struct {
	typ    types.Type
	expr   func() ast.Expr
	stable bool
	from   *types.Var  // the variable that a stable capture reads
	part   *structPart // if it points to a field of a struct
	ref    bool        // the capture is the address of from
}

// pointee returns the variable whose address c is, or nil.
func (c capture) pointee() *types.Var {
	if c.ref {
		return c.from
	}
	return nil
}

// functionVar is what a variable holds: a function, a list of them or a map of
// them.
type functionVar struct {
	list     bool
	null     bool // a list or map that is nil if it has no elements
	elements []*functionValue
	// when has a number for each element that is there only if a branch ran. The
	// number is 1 then and otherwise 0. It is nil for any other element. See
	// function_lists.go.
	when []*capture
	// mapped is set for a map, which also has a key for each element. The last one
	// with a key counts. See function_tables.go.
	mapped bool
	keys   []mapEntryKey
	room   *spareRoom
}

func (v *functionVar) key() string {
	var ids []string
	for i, e := range v.elements {
		id := 0
		if e.code != nil {
			id = e.code.id
		}
		text := fmt.Sprint(id)
		if v.guard(i) != nil {
			text += "?"
		}
		if v.mapped {
			text += "@" + v.keys[i].text()
		}
		ids = append(ids, text)
	}
	return fmt.Sprintf("%t:%t:%t:%t:%s", v.list, v.null, v.mapped, v.room != nil, strings.Join(ids, ","))
}

func (v *functionVar) captures() []capture {
	var out []capture
	for _, e := range v.elements {
		out = append(out, e.captures...)
	}
	for _, c := range v.when {
		if c != nil {
			out = append(out, *c)
		}
	}
	for _, k := range v.keys {
		if k.kept != nil {
			out = append(out, *k.kept)
		}
	}
	return out
}

// rebuild returns v with other expressions for its captures.
func (v *functionVar) rebuild(next func(capture) capture) *functionVar {
	out := &functionVar{list: v.list, null: v.null, mapped: v.mapped, room: v.room}
	for _, e := range v.elements {
		n := &functionValue{code: e.code}
		for _, c := range e.captures {
			n.captures = append(n.captures, next(c))
		}
		out.elements = append(out.elements, n)
	}
	again := func(c *capture) *capture {
		if c == nil {
			return nil
		}
		other := next(*c)
		return &other
	}
	for _, c := range v.when {
		out.when = append(out.when, again(c))
	}
	for _, k := range v.keys {
		out.keys = append(out.keys, mapEntryKey{value: k.value, kept: again(k.kept)})
	}
	return out
}

// functionCopy is a copy with its own parameters.
type functionCopy struct {
	code    *functionCode
	unit    *copyUnit
	fn      *types.Func
	params  []*types.Var
	results []*types.Var
	started bool
	done    bool
	key     string
	reused  bool // a call reached the copy while it was made

	result      *functionValue // what the copy returns, in its own variables
	returnsKept bool           // the copy returns the only capture of result
}

// typeKey numbers types, because two local types can have the same name.
func (c *copier) typeKey(t types.Type) string {
	n, ok := c.types.At(t).(int)
	if !ok {
		n = c.types.Len()
		c.types.Set(t, n)
	}
	return fmt.Sprint(n)
}

func (c *copier) declared(fn *types.Func, targs []types.Type, recv types.Type, pos token.Pos) *functionCode {
	if recv != nil {
		targs = receiverArguments(recv)
	}
	key := fmt.Sprintf("%p", fn.Origin())
	for _, t := range targs {
		key += "," + c.typeKey(t)
	}
	if recv != nil {
		key += "|" + c.typeKey(recv)
	}
	if code := c.codes[key]; code != nil {
		return code
	}
	src, decl := c.table.declaration(fn)
	sig := fn.Origin().Signature()
	subst := substitution(typeParameters(fn), targs)
	if recv != nil {
		if s := substitute(types.NewSignatureType(nil, nil, nil, sig.Params(), sig.Results(), sig.Variadic()), subst); s != nil {
			sig = s.(*types.Signature)
		} else {
			panic(copyError{pos: pos, msg: "unsupported type arguments of " + fn.Name()})
		}
		sig = types.NewSignatureType(nil, nil, nil, sig.Params(), sig.Results(), sig.Variadic())
	} else if len(targs) != 0 {
		t, err := types.Instantiate(nil, sig, targs, false)
		if err != nil {
			panic(copyError{pos: pos, msg: "unsupported type arguments: " + err.Error()})
		}
		sig = t.(*types.Signature)
	}
	code := &functionCode{id: len(c.codes) + len(c.literals) + 1, src: src, decl: decl, name: fn.Name(), fn: fn, targs: targs, subst: subst, recv: recv, sig: sig}
	if recv != nil {
		code.keeps = 1
	}
	c.codes[key] = code
	return code
}

// call returns the call of v with the arguments of e.
func (u *copyUnit) call(v *functionValue, e *ast.CallExpr) ast.Expr {
	fn, args, sig := u.bind(v, e)
	out := &ast.CallExpr{Fun: fn, Lparen: e.Lparen, Args: args, Rparen: e.Rparen}
	if sig.Variadic() {
		out.Ellipsis = e.Ellipsis
	}
	u.retype(e, out)
	if t := u.c.info.Types[out]; holdsFunctions(t.Type) {
		u.failBecause(e.Pos(), unfollowedResult, errReturnedList)
	} else if tuple, ok := t.Type.(*types.Tuple); ok && slices.ContainsFunc(tupleTypes(tuple), holdsFunctions) {
		u.fail(e.Pos(), "a function is returned beside another result")
	}
	return out
}

// bind finds the function to call instead of v, its arguments and signature.
func (u *copyUnit) bind(v *functionValue, e *ast.CallExpr) (ast.Expr, []ast.Expr, *types.Signature) {
	code := v.code
	if code == nil {
		// Go evaluates the arguments and then panics.
		none := &functionVar{list: true, mapped: true, room: &spareRoom{}}
		v = u.choiceOf(none, mapEntryKey{value: constant.MakeInt64(0)}, types.Typ[types.Int], u.src.info.TypeOf(e.Fun), "", e)
		code = v.code
	}
	if code.loop != nil {
		u.fail(e.Pos(), unknownYield)
	}
	if v.object != nil {
		u.fail(e.Pos(), "a call that can change a struct with functions, inside another expression")
	}
	takes := slices.ContainsFunc(tupleTypes(code.sig.Params()), holdsFunctions)
	if code.lit == nil && !takes && !code.parts {
		if takesFunctions(code.sig) && len(code.targs) == 0 && code.decl != nil {
			if out := u.attempt(func() (ast.Expr, []ast.Expr, *types.Signature) { return u.bindCopy(v, e) }); out != nil {
				return out.fn, out.args, out.sig
			}
		}
		if u.c.instantiates(code) {
			if out := u.attempt(func() (ast.Expr, []ast.Expr, *types.Signature) { return u.bindCopy(v, e) }); out != nil {
				return out.fn, out.args, out.sig
			}
		} else if len(code.targs) == 0 && (u.lends(v, e) || u.reveals(v, e)) {
			if out := u.attempt(func() (ast.Expr, []ast.Expr, *types.Signature) { return u.bindCopy(v, e) }); out != nil {
				return out.fn, out.args, out.sig
			}
		} else if len(code.targs) == 0 && code.decl != nil && u.copies(code.fn) {
			if out := u.attempt(func() (ast.Expr, []ast.Expr, *types.Signature) { return u.bindCopy(v, e) }); out != nil {
				return out.fn, out.args, out.sig
			}
		}
		var args []ast.Expr
		for _, a := range e.Args {
			args = append(args, u.expr(a))
		}
		return u.reference(v, e.Fun.Pos()), args, code.sig
	}
	return u.bindCopy(v, e)
}

// copies reports whether to call a copy of f instead of f.
func (u *copyUnit) copies(f *types.Func) bool {
	if sameModule(u.pkg.pkg, f.Pkg()) {
		return u.c.more.help(u.c.table.reason(f)) || u.c.small && u.c.table.reason(f).branches || u.c.table.needsCopy(f, u.c.generic) || u.c.unknown && u.c.table.reason(f).contexts
	}
	return copiesTexts(f.Pkg()) && u.c.table.reason(f).texts || reservesTexts(f.Pkg()) && u.c.table.reason(f).reserves || libraryCopy(f)
}

// attempt makes an optional copy: the caller can call the function itself.
func (u *copyUnit) attempt(bind func() (ast.Expr, []ast.Expr, *types.Signature)) (out *boundCall) {
	pending := len(u.pending)
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(copyError); !ok {
				panic(r)
			}
			for key, cp := range u.c.copies {
				if !cp.done && !cp.unit.outer {
					if cp.reused {
						panic(r) // Another copy may call this one.
					}
					delete(u.c.copies, key)
				}
			}
			out = nil
			u.pending = u.pending[:pending]
		}
	}()
	for _, cp := range u.c.copies {
		if !cp.done {
			old := cp.unit.outer
			cp.unit.outer = true
			defer func() { cp.unit.outer = old }()
		}
	}
	fn, args, sig := bind()
	return &boundCall{fn, args, sig}
}

type boundCall struct {
	fn   ast.Expr
	args []ast.Expr
	sig  *types.Signature
}

// reference names the declared function of v for a call.
func (u *copyUnit) reference(v *functionValue, pos token.Pos) ast.Expr {
	code := v.code
	if code.recv == nil {
		id := u.c.use(code.fn, pos)
		u.c.info.Types[id] = types.TypeAndValue{Type: code.sig}
		if len(code.targs) != 0 {
			u.c.info.Instances[id] = types.Instance{TypeArgs: typeList(code.targs), Type: code.sig}
		}
		return id
	}
	sel := types.NewMethodSet(code.recv).Lookup(code.fn.Pkg(), code.fn.Name())
	if sel == nil || sel.Obj().(*types.Func).Origin() != code.fn.Origin() {
		u.fail(pos, "unsupported method value")
	}
	e := &ast.SelectorExpr{X: v.captures[0].expr(), Sel: u.c.use(code.fn, pos)}
	u.c.info.Selections[e] = sel
	u.c.info.Types[e] = types.TypeAndValue{Type: code.sig}
	return e
}

// slot is a parameter of a copy, with the argument for it.
type slot struct {
	typ    types.Type
	expr   func() ast.Expr
	stable bool
	ref    bool                        // the argument is the address of a variable
	set    func(*copyUnit, *types.Var) // tells the copy what the parameter is
	name   string
	// The rest is for code that goes inline.
	from   types.Object // the parameter in the source
	points *types.Var   // what the argument points to, if that is a variable
	list   *listName    // see sameList
	window *listWindow  // see windowArgument
}

func (u *copyUnit) bindCopy(v *functionValue, e *ast.CallExpr) (ast.Expr, []ast.Expr, *types.Signature) {
	cp, args := u.copyFor(v, e, false)
	cp.emit()
	id := u.c.use(cp.fn, e.Fun.Pos())
	return id, args, cp.fn.Signature()
}

// boundSlots are the parameters of a copy for one call.
type boundSlots struct {
	slots    []slot
	setups   []func(*copyUnit) // run after the slots are set
	key      string            // names the copy
	tail     []ast.Expr        // the arguments for a variadic parameter
	variadic bool
	names    declaredNames
}

// slotsFor lists the parameters that the code of v needs for the call e. If
// inline is set, the code goes where the call is, so it can use the variables
// around a literal as they are. See value for held.
func (u *copyUnit) slotsFor(v *functionValue, e *ast.CallExpr, held, inline bool) *boundSlots {
	code := v.code
	if code.decl == nil {
		u.fail(e.Pos(), "a function is passed to "+code.name+", which has no Go source")
	}
	params := code.sig.Params()
	if len(e.Args) == 1 && params.Len() != 1 {
		if _, ok := u.src.info.TypeOf(e.Args[0]).(*types.Tuple); ok {
			u.fail(e.Pos(), "the results of one call are the arguments of a call that uses functions")
		}
	}
	u.checkElements(v, e)
	var slots []slot
	setups := []func(*copyUnit){}
	key := fmt.Sprint(code.id)
	// The captures come first, because Go has the function before it evaluates
	// the arguments.
	next := 0
	keep := func(known *functionVar, captures []capture, bind func(*copyUnit, *functionVar)) {
		if known.mapped && known.room != nil {
			known.room.used = true // Somebody else has the map now.
		}
		vars := make([]*types.Var, len(captures))
		for i, c := range captures {
			if inline && c.stable {
				continue
			}
			slots = append(slots, slot{typ: c.typ, expr: c.expr, stable: c.stable, ref: c.ref, name: captureName(c), set: func(_ *copyUnit, p *types.Var) { vars[i] = p }})
		}
		setups = append(setups, func(n *copyUnit) {
			i := 0
			inside := known.rebuild(func(capture) capture {
				at := i
				i++
				if vars[at] == nil {
					return captures[at]
				}
				return n.captured(vars[at])
			})
			inside.lend()
			bind(n, inside)
		})
	}
	names := parameterNames(code)
	if v.object != nil {
		if names.recv != nil {
			setups = append(setups, func(n *copyUnit) { n.objects[code.src.info.Defs[names.recv]] = v.object })
		}
	} else if code.recv != nil {
		c := v.captures[0]
		if c.part != nil {
			var from types.Object
			if names.recv != nil {
				from = code.src.info.Defs[names.recv]
			}
			key += u.c.partKey(c.part)
			slots = append(slots, u.partSlots(c.part, from, code.src, code.decl, e.Pos())...)
		} else {
			s := slot{typ: c.typ, expr: c.expr, stable: c.stable, ref: c.ref, name: names.recvName(), set: func(n *copyUnit, p *types.Var) {
				if names.recv != nil {
					n.define(code.src.info.Defs[names.recv], p)
				}
			}}
			if inline && names.recv != nil {
				s.from, s.points = code.src.info.Defs[names.recv], c.pointee()
				if fun, ok := callee(e).(*ast.SelectorExpr); ok {
					s.list = u.sameList(code, s.from, e, fun.X)
				}
			}
			slots = append(slots, s)
		}
	}
	for _, f := range code.free {
		if f.value != nil {
			setups = append(setups, func(n *copyUnit) { n.values[f.from] = f.value })
			continue
		}
		if f.split {
			if !inline {
				u.fail(e.Pos(), "a function literal changes "+f.from.Name()+" around it")
			}
			setups = append(setups, func(n *copyUnit) { n.splits[f.from] = code.unit.splits[f.from] })
			continue
		}
		if f.known != nil {
			n := len(f.known.captures())
			keep(f.known, v.captures[next:next+n], func(n *copyUnit, known *functionVar) { n.known[f.from] = known })
			next += n
			continue
		}
		c := v.captures[next]
		next++
		if inline && c.stable && c.from != nil && (c.ref || !f.byRef) {
			setups = append(setups, func(n *copyUnit) {
				if f.state != nil {
					n.reach(f.state, c.from)
				} else if f.points {
					n.pointees[f.from] = c.from
				} else {
					n.define(f.from, c.from)
				}
			})
			continue
		}
		slots = append(slots, slot{typ: c.typ, expr: c.expr, stable: c.stable, ref: c.ref, name: f.from.Name(), set: func(n *copyUnit, p *types.Var) {
			if f.state != nil {
				n.reach(f.state, p)
			} else if f.byRef {
				n.refs[f.from] = p
			} else {
				n.define(f.from, p)
			}
			if t := u.revealed[f.from]; t != nil {
				n.reveal(f.from, t)
			}
		}})
	}
	tail := []ast.Expr{}
	variadic := false
	for i := range params.Len() {
		p := params.At(i)
		var from types.Object
		name := "_"
		if id := names.params[i]; id != nil {
			from, name = code.src.info.Defs[id], id.Name
		}
		last := code.sig.Variadic() && i == params.Len()-1
		var known *functionVar
		if structs := isStructList(p.Type()); (structs || isFunctionStruct(p.Type())) && from != nil && !u.adds(code, from) {
			switch {
			case last && !e.Ellipsis.IsValid():
				known = &functionVar{list: true, null: len(e.Args) == i}
				for _, a := range e.Args[i:] {
					one := u.followed(a, held)
					if one == nil {
						known = nil
						break
					}
					known.elements = append(known.elements, one.elements...)
				}
			default:
				known = u.followed(e.Args[i], held)
			}
		}
		if known != nil || holdsFunctions(p.Type()) && (i >= len(e.Args) || !u.unknownFunction(e.Args[i])) {
			switch {
			case known != nil:
			case last && !e.Ellipsis.IsValid():
				known = &functionVar{list: true, null: len(e.Args) == i}
				for _, a := range e.Args[i:] {
					known.elements = append(known.elements, u.mustValue(a, held))
				}
			case isFunctionList(p.Type()):
				known = u.mustList(e.Args[i])
			default:
				known = &functionVar{elements: []*functionValue{u.mustValue(e.Args[i], held)}}
			}
			key += fmt.Sprintf("/%d=%s", i, known.key())
			keep(known, known.captures(), func(n *copyUnit, known *functionVar) {
				if from != nil {
					n.known[from] = known
				}
			})
			continue
		}
		set := func(n *copyUnit, v *types.Var) {
			if from != nil {
				n.define(from, v)
			}
		}
		if last {
			variadic = true
			for _, a := range e.Args[i:] {
				tail = append(tail, u.expr(a))
			}
			slots = append(slots, slot{typ: p.Type(), set: set, name: name})
			continue
		}
		if v := u.text(e.Args[i]); v != nil {
			key += fmt.Sprintf("/%d=text", i)
			slots = append(slots, u.textSlot(v, from, code, e.Pos()))
			continue
		}
		if t := u.behind(e.Args[i]); t != nil && hidesPointer(p.Type()) && code.decl != nil && code.lit == nil && revealsIn(u.pkg.pkg, code.fn.Pkg()) {
			key += fmt.Sprintf("/%d:%s", i, u.c.typeKey(t))
			slots = append(slots, u.revealSlots(e.Args[i], t, from, code, &key)...)
			continue
		}
		if part := u.passed(e.Args[i]); part != nil && code.decl != nil && code.lit == nil && structPointer(p.Type()) != nil {
			key += fmt.Sprintf("/%d", i) + u.c.partKey(part)
			slots = append(slots, u.partSlots(part, from, code.src, code.decl, e.Pos())...)
			continue
		}
		if inline {
			if w := u.windowArgument(code, from, e, e.Args[i]); w != nil {
				slots = append(slots, slot{typ: p.Type(), set: set, name: name, window: w})
				continue
			}
		}
		x := u.argument(e.Args[i], p.Type())
		s := slot{typ: p.Type(), expr: x.expr, stable: x.stable, ref: x.ref, set: set, name: name}
		if inline {
			s.from, s.points, s.list = from, x.pointee(), u.sameList(code, from, e, e.Args[i])
		}
		slots = append(slots, s)
	}
	return &boundSlots{slots, setups, key, tail, variadic, names}
}

// copyFor finds the copy of the code of v for the functions that e passes, and
// the arguments for its parameters. See value for held.
func (u *copyUnit) copyFor(v *functionValue, e *ast.CallExpr, held bool) (*functionCopy, []ast.Expr) {
	code := v.code
	bound := u.slotsFor(v, e, held, false)
	slots, key, names, variadic := bound.slots, bound.key, bound.names, bound.variadic
	// Vergo follows a struct that a function gets as its first argument.
	// Its own struct comes before one that it has a pointer to, such as a logger.
	// Reading a stable argument earlier makes no difference.
	first := func(s slot) bool { return s.stable && structPointer(s.typ) != nil }
	i := slices.IndexFunc(slots, func(s slot) bool { return first(s) && s.ref })
	if i < 0 {
		i = slices.IndexFunc(slots, first)
	}
	if i < 0 {
		// The arguments before it can also be the ones without effects.
		i = slices.IndexFunc(slots, func(s slot) bool { return s.typ != nil && structPointer(s.typ) != nil })
		if i > 0 && slices.ContainsFunc(slots[:i], func(s slot) bool { return !s.stable && (s.expr == nil || u.repeatable(s.expr()) == nil) }) {
			i = -1
		}
	}
	if i > 0 {
		s := slots[i]
		slots = slices.Insert(slices.Delete(slots, i, i+1), 0, s)
		key += fmt.Sprintf("/first=%d", i)
	}
	var args []ast.Expr
	for _, s := range slots {
		if s.expr != nil {
			args = append(args, s.expr())
		}
	}
	args = append(args, bound.tail...)
	if cp := u.c.copies[key]; cp != nil {
		cp.reused = cp.reused || !cp.done
		return cp, args
	}
	if u.c.count++; u.c.count > maxFunctionCopies {
		u.fail(e.Pos(), "too many copies of functions that take functions")
	}
	cp := &functionCopy{code: code, key: key}
	n := u.c.unitFor(code)
	pkg := n.pkg
	n.start()
	cp.unit = n
	for _, s := range slots {
		p := types.NewParam(n.node.Pos(), pkg.pkg, s.name, s.typ)
		n.owned[p] = true
		s.set(n, p)
		cp.params = append(cp.params, p)
	}
	for _, set := range bound.setups {
		set(n)
	}
	for i := range code.sig.Results().Len() {
		r := code.sig.Results().At(i)
		if id := names.results[i]; id != nil {
			cp.results = append(cp.results, n.variable(code.src.info.Defs[id].(*types.Var)))
			continue
		}
		cp.results = append(cp.results, types.NewVar(r.Pos(), pkg.pkg, "", r.Type()))
	}
	for range n.gives {
		cp.results = append(cp.results, types.NewVar(n.node.Pos(), pkg.pkg, "", byteSlice))
	}
	sig := types.NewSignatureType(nil, nil, nil, types.NewTuple(cp.params...), types.NewTuple(cp.results...), variadic)
	cp.fn = types.NewFunc(n.node.Pos(), pkg.pkg, n.name, sig)
	u.c.copies[key] = cp
	return cp, args
}

// unitFor returns a unit for the code. Its caller starts it.
func (c *copier) unitFor(code *functionCode) *copyUnit {
	n := &copyUnit{c: c, src: code.src, decl: code.decl, node: code.decl, subst: code.subst}
	if code.lit != nil {
		n.pkg, n.node, n.subst, n.elements = code.unit.pkg, code.lit, code.unit.subst, code.elements
	} else {
		n.pkg = c.packageOf(code.src.info.Defs[code.decl.Name].Pkg())
	}
	n.name = n.pkg.unique(code.name)
	return n
}

func captureName(c capture) string {
	if c.from != nil {
		return c.from.Name()
	}
	return "kept"
}

func (p *copyPackage) unique(name string) string {
	p.names[name]++
	if n := p.names[name]; n > 1 {
		return p.unique(fmt.Sprintf("%s_%d", name, n))
	}
	return name
}

// declaredNames are the names in the source of a function, nil where it has none.
type declaredNames struct {
	recv            *ast.Ident
	params, results []*ast.Ident
}

func (d declaredNames) recvName() string {
	if d.recv == nil {
		return "_"
	}
	return d.recv.Name
}

func parameterNames(code *functionCode) declaredNames {
	list := func(fields *ast.FieldList) []*ast.Ident {
		var out []*ast.Ident
		if fields != nil {
			for _, f := range fields.List {
				if len(f.Names) == 0 {
					out = append(out, nil)
				}
				out = append(out, f.Names...)
			}
		}
		return out
	}
	t := code.decl.Type
	var d declaredNames
	if code.lit != nil {
		t = code.lit.Type
	} else if names := list(code.decl.Recv); len(names) != 0 {
		d.recv = names[0]
	}
	d.params, d.results = list(t.Params), list(t.Results)
	return d
}

// source is the syntax that the copy is made from.
func (cp *functionCopy) source() (*ast.FuncType, *ast.BlockStmt) {
	if cp.code.lit != nil {
		return cp.code.lit.Type, cp.code.lit.Body
	}
	return cp.code.decl.Type, cp.code.decl.Body
}

// emit writes the body of the copy.
func (cp *functionCopy) emit() {
	if cp.started {
		return
	}
	cp.started = true
	_, body := cp.source()
	if slices.ContainsFunc(cp.results, func(v *types.Var) bool { return holdsFunctions(v.Type()) }) {
		cp.unit.failBecause(cp.unit.node.Pos(), unfollowedResult, errReturnedList)
	}
	out := cp.unit.whole(body)
	if len(cp.unit.gives) != 0 {
		out.List = append(out.List, cp.unit.giveTexts(body.Rbrace))
	}
	cp.declare(out)
}

func (cp *functionCopy) declare(body *ast.BlockStmt) {
	u, c := cp.unit, cp.unit.c
	t, _ := cp.source()
	pos := t.Pos()
	field := func(v *types.Var) *ast.Field {
		return &ast.Field{Names: []*ast.Ident{c.definition(v)}, Type: &ast.Ident{NamePos: pos, Name: "_"}}
	}
	params, results := &ast.FieldList{Opening: pos, Closing: pos}, &ast.FieldList{}
	for _, p := range cp.params {
		params.List = append(params.List, field(p))
	}
	for _, r := range cp.results {
		f := field(r)
		if r.Name() == "" {
			f.Names = nil
		}
		results.List = append(results.List, f)
	}
	decl := &ast.FuncDecl{Name: c.definition(cp.fn), Type: &ast.FuncType{Func: pos, Params: params, Results: results}, Body: body}
	u.mark(decl)
	c.add(u.pkg, u.src, cp.code.decl, decl)
	cp.done = true
}
