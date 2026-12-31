package core

import (
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A rule often makes the objects that it checks:
//
//	func RulePutThenGet(key, val string) bool {
//		s := &Manager{store: fakeStore{}}
//		ctx := s.withSession(context.Background(), &session{values: map[string]any{}})
//		s.Put(ctx, key, val)
//		return s.GetString(ctx, key) == val
//	}
//
// The code behind it finds pointers in contexts, returns pointers that it was
// given and calls methods of interfaces. No model describes all of that. But
// everything that a pointer can lead to here is known. So for a rule that has no
// other model, this file runs the rule with unknown inputs and writes down what is
// left:
//
//	func RulePutThenGet(key, val string) bool {
//		values := map[string]any{}
//		values[key] = val
//		text, ok := values[key].(string)
//		...
//
// The code of the functions stands where the calls were. Each field of a struct
// that the rule makes is a variable, and pointers to it are gone. The type checker
// checks the result, and nothing after that knows where it came from.
//
// While it runs, a foldState says what each variable holds. A number, a text or a
// slice is Go code. A pointer to a struct that the rule made, a function, a context
// or an interface with such a value is a foldValue that exists only here.
//
//   - Where two ways meet, a variable that holds different numbers is an ordinary
//     variable. One that holds different pointers is lost. If the code reads it,
//     everything starts again, and the code after the branch is written twice,
//     see foldRegion.
//   - A loop runs until nothing more changes from pass to pass.
//   - Go leaves the order of some operands open. An operand that a later one
//     changes stops the rewrite, see check and foldRead.
//
// Whatever does not fit stops the rewrite, and the rule stays without a model.

const (
	maxFoldNodes    = 20000
	maxFoldPaths    = 200
	maxFoldRestarts = 60
	maxFoldDepth    = 60
	maxFoldSize     = 1500 // statements in the result
)

// foldError says why a rule has no such form.
type foldError struct {
	pos token.Pos
	msg string
}

// foldSplit starts again with branches whose ends do not meet.
type foldSplit struct{ regions []string }

// unfolder rewrites one rule.
type unfolder struct {
	names  *handed // for the names of types and functions
	table  *sourceTable
	split  map[string]bool // the regions whose ends do not meet
	st     *foldState
	out    *[]*foldNode
	path   *foldPath
	region *foldRegion
	seq    int
	labels int // counts labels, never goes back
	suffix string
	depth  int
	nodes  int
	paths  int
	tick   int            // counts writes to variables, never goes back
	wrote  map[string]int // when a variable changed last
	heap   int            // when a slice, a map or a struct behind an unknown pointer changed last
	fixed  map[string]bool
	// aliased has arrays that a slice or a write to an element can change.
	aliased map[string]bool
	calling bool // The code calls the method that it selects.
	handing bool // The code writes the arguments of a call.
	active  map[*types.Func]int
	// contexts is set if the result is right only because of what package context
	// documents.
	contexts bool
	inLoop   int
	deep     bool         // Every function of the module goes where its call is.
	outside  bool         // So does the code of other modules, and a literal of a list of structs exists only here.
	inside   *foldLiteral // the function literal that is written as one, or nil
}

// foldLiteral is a function that stays one, because other code calls it.
type foldLiteral struct{ frame *foldFrame }

// foldCell is a variable of the result, or a struct with one for each field.
type foldCell struct {
	name   string
	t      types.Type
	fields []*foldCell // nil for the blank fields
	split  bool
}

type foldState struct {
	vals   map[*foldCell]*foldValue
	defers map[*foldFrame][]*foldDefer
	dead   bool // Nothing runs after this point.
}

type foldDefer struct {
	call *ast.CallExpr
	fun  *foldValue
	args []*foldValue
}

func (s *foldState) clone() *foldState {
	return &foldState{vals: maps.Clone(s.vals), defers: maps.Clone(s.defers), dead: s.dead}
}

// foldFrame is one call of a function.
type foldFrame struct {
	info    *types.Info
	pkg     *types.Package
	decl    ast.Node
	uses    *variableUses
	sig     *types.Signature
	vars    map[types.Object]*foldCell
	around  *foldFrame // of the function around a literal
	types   map[*types.TypeParam]types.Type
	results []*foldCell
	region  *foldRegion // nil for the rule
	jumps   []foldJump
}

type foldJump struct {
	label  types.Object
	end    func()      // break
	next   func()      // continue, or nil
	target *foldRegion // of break, or nil for a loop
	again  *foldRegion // of continue
}

// foldRegion is code that several ways can leave for the same place: a call or a
// branch. If it is split, there is only one such way in each run.
type foldRegion struct {
	id       string
	label    string
	around   *foldRegion
	boundary bool // the body of a loop, or the rule
	count    map[token.Pos]int
	exits    []*foldState
	loops    int
}

// foldPath is one way through the split branches of a loop body or of the rule.
type foldPath struct {
	choices []int
	pos     int
	nodes   []*foldNode
}

func (g *graph) unfoldedRoot(f *ssa.Function) (*Program, error) {
	obj, ok := f.Object().(*types.Func)
	table := g.errors.sources
	if !ok || !g.rule || table == nil || g.owned || g.unknown != nil || g.linked || f.Parent() != nil || f.Synthetic != "" || len(typeParameters(obj)) != 0 || obj.Signature().Recv() != nil {
		return nil, nil
	}
	var first error
	for _, how := range foldWays {
		p, err := g.unfolded(f, obj, how)
		if err == nil {
			return p, nil
		}
		if first == nil {
			first = err
		}
	}
	return nil, first
}

// foldWay says how much of the code exists only while the rule runs here.
type foldWay struct{ deep, outside bool }

var foldWays = []foldWay{{}, {deep: true}, {deep: true, outside: true}}

func (g *graph) unfolded(f *ssa.Function, obj *types.Func, how foldWay) (*Program, error) {
	table := g.errors.sources
	fn, pkg, contexts, err := table.unfold(f.Prog, obj, how, types.SizesFor("gc", map[int]string{32: "386", 64: "amd64"}[g.bits]))
	if err != nil {
		return nil, err
	}
	src := table.packages[pkg]
	g.errors.code.own.copies = append(g.errors.code.own.copies, func() { g.errors.releaseCopy(f.Prog, pkg, src) })
	defer delete(table.packages, pkg)
	next := g.fresh()
	next.rule, next.owned = true, true
	p, err := next.outside(fn)
	if err != nil {
		return nil, err
	}
	if contexts {
		p.Erased |= erasedContexts
	}
	return p, nil
}

// unfold returns the rewritten rule in a package of its own.
func (t *sourceTable) unfold(prog *ssa.Program, root *types.Func, how foldWay, sizes types.Sizes) (fn *ssa.Function, pkg *types.Package, contexts bool, err error) {
	source, h, contexts, err := t.unfoldedSource(prog, root, how)
	if err != nil {
		return nil, nil, false, err
	}
	pkg = types.NewPackage(root.Pkg().Path(), root.Pkg().Name())
	for _, name := range sortedKeys(h.scope) {
		pkg.Scope().Insert(h.scope[name])
	}
	file, err := parser.ParseFile(prog.Fset, "vergo-unfolded.go", source, parser.SkipObjectResolution)
	if err != nil {
		return nil, nil, false, fmt.Errorf("unfolded code: %w", err)
	}
	info := newInfo()
	config := types.Config{Importer: packageImporter{}, Sizes: sizes, GoVersion: root.Pkg().GoVersion(), Error: func(problem error) {
		if e, ok := problem.(types.Error); err == nil && (!ok || !e.Soft) {
			err = fmt.Errorf("unfolded code: %w", problem)
		}
	}}
	_ = types.NewChecker(&config, prog.Fset, pkg, info).Files([]*ast.File{file})
	if err != nil {
		return nil, nil, false, err
	}
	for id, o := range info.Uses {
		if real := h.real[o]; real != nil {
			info.Uses[id] = real
		}
	}
	made, ok := pkg.Scope().Lookup(root.Name()).(*types.Func)
	if !ok || !types.Identical(made.Signature(), root.Signature()) {
		return nil, nil, false, fmt.Errorf("%s: unfolded code has another signature", root.Name())
	}
	t.packages[pkg] = &packageSource{info: info, syntax: []*ast.File{file}, temporary: true}
	if p := prog.CreatePackage(pkg, []*ast.File{file}, info, false); !builds(p) {
		delete(t.packages, pkg)
		return nil, nil, false, errors.New("unfolded code has no SSA form")
	}
	return prog.FuncValue(made), pkg, contexts, nil
}

// errUnfold marks an expected refusal of a speculative rewrite.
var errUnfold = errors.New("cannot unfold this rule")

// unfoldedSource writes the rule as Go code.
func (t *sourceTable) unfoldedSource(prog *ssa.Program, root *types.Func, how foldWay) (source string, h *handed, contexts bool, err error) {
	defer func() {
		if r := recover(); r != nil {
			var problem foldError
			switch v := r.(type) {
			case foldError:
				problem = v
			case handedError:
				problem = foldError(v)
			default:
				panic(r)
			}
			err = &instructionError{
				position: prog.Fset.PositionFor(problem.pos, false),
				code:     "unsupported_operation", message: problem.msg,
				feature: FeaturePointer, cause: errUnfold,
			}
			source = ""
		}
	}()
	src, decl := t.declaration(root)
	if decl == nil {
		return "", nil, false, errors.New("a rule without source")
	}
	h = &handed{table: t, prog: prog, root: root, named: map[string]int{}, scope: map[string]types.Object{}, real: map[types.Object]types.Object{}, objects: map[types.Object]string{}, locals: map[string]bool{}}
	split := map[string]bool{}
	nodes := 0
	for range maxFoldRestarts {
		u := &unfolder{names: h, deep: how.deep, outside: how.outside, table: t, split: split, wrote: map[string]int{}, fixed: map[string]bool{}, aliased: map[string]bool{}, active: map[*types.Func]int{}, nodes: nodes}
		body, ok := u.rule(src, decl, root)
		nodes = u.nodes
		if ok {
			text, size := h.foldedFunction(root, body, u.aliased)
			if size > maxFoldSize {
				panic(foldError{decl.Pos(), "too much code after the calls are written out"})
			}
			return "package " + root.Pkg().Name() + "\n\n" + text, h, u.contexts, nil
		}
	}
	panic(foldError{decl.Pos(), "too many branches that lead to different pointers"})
}

// rule runs the rule. It returns false if a region has to be split first.
func (u *unfolder) rule(src *packageSource, decl *ast.FuncDecl, root *types.Func) (body []*foldNode, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			s, isSplit := r.(foldSplit)
			if !isSplit {
				panic(r)
			}
			again := false
			for _, id := range s.regions {
				again = again || !u.split[id]
				u.split[id] = true
			}
			if !again {
				panic(foldError{decl.Pos(), "a pointer that depends on what a loop does"})
			}
			body, ok = nil, false
		}
	}()
	u.st = &foldState{vals: map[*foldCell]*foldValue{}, defers: map[*foldFrame][]*foldDefer{}}
	body = u.explore(func() {
		u.region = &foldRegion{id: "", boundary: true, count: map[token.Pos]int{}}
		f := &foldFrame{info: src.info, pkg: root.Pkg(), decl: decl, uses: src.variableUses(decl), sig: root.Signature(), vars: map[types.Object]*foldCell{}}
		for v := range root.Signature().Params().Variables() {
			if v.Name() == "" || v.Name() == "_" {
				continue
			}
			whole := plainValue(v.Type(), foldCode{{v: paramName(v)}})
			c := &foldCell{name: paramName(v), t: v.Type()}
			if u.splits(v.Type()) {
				c = u.newCell(v.Type(), v.Name())
				u.assign(c, whole, v.Pos())
			} else {
				u.st.vals[c] = whole
			}
			f.vars[v] = c
		}
		u.resultCells(f, decl.Pos())
		u.block(f, decl.Body.List)
		if !u.st.dead {
			u.returns(f, decl.Pos())
		}
	})
	return body, true
}

func paramName(v *types.Var) string { return v.Name() + "_in" }

// explore runs code once for each way through its split branches, and puts the
// ways together.
func (u *unfolder) explore(run func()) []*foldNode {
	start, seq, suffix, out, outer, region := u.st, u.seq, u.suffix, u.out, u.path, u.region
	last := seq + 1000
	depth, inLoop := u.depth, u.inLoop
	defer func() {
		u.seq, u.suffix, u.out, u.path, u.region = last, suffix, out, outer, region
		u.depth, u.inLoop = depth, inLoop
	}()
	var tree []*foldNode
	var nodes []*foldNode
	var choices []int
	for {
		if u.paths++; u.paths > maxFoldPaths {
			u.fail(token.NoPos, "too many ways through the code of a rule")
		}
		var list []*foldNode
		at := len(choices) - 1
		u.st, u.seq, u.suffix, u.out, u.region, u.path = start.clone(), seq, suffix, &list, region, &foldPath{choices: slices.Clone(choices)}
		run()
		last = max(last, u.seq)
		if at < 0 {
			tree, nodes = list, u.path.nodes
		} else {
			nodes[at].els = u.path.nodes[at].els
			nodes = append(nodes[:at+1:at+1], u.path.nodes[at+1:]...)
		}
		choices = u.path.choices
		for len(choices) != 0 && choices[len(choices)-1] == 1 {
			choices = choices[:len(choices)-1]
		}
		if len(choices) == 0 {
			return tree
		}
		choices[len(choices)-1] = 1
	}
}

// choose goes one way at a branch, and stays there until the end of this run.
func (u *unfolder) choose(cond foldCode) bool {
	p := u.path
	if p.pos == len(p.choices) {
		p.choices = append(p.choices, 0)
	}
	choice := p.choices[p.pos]
	p.pos++
	n := &foldNode{op: foldIf, code: cond}
	u.emit(n)
	p.nodes = append(p.nodes, n)
	u.suffix += string(rune('a' + choice))
	if choice == 0 {
		u.out = &n.body
	} else {
		u.out = &n.els
	}
	return choice == 0
}

func (u *unfolder) fail(pos token.Pos, msg string) {
	panic(foldError{pos, msg})
}

func (u *unfolder) enter(pos token.Pos) *foldRegion {
	around := u.region
	around.count[pos]++
	u.region = &foldRegion{id: fmt.Sprintf("%s/%d.%d", around.id, pos, around.count[pos]), around: around, count: map[token.Pos]int{}, loops: u.inLoop}
	return u.region
}

func (u *unfolder) isSplit(r *foldRegion) bool { return r != nil && u.split[r.id] }

// ways returns the regions to split so that code after r runs once for each way
// through it.
func (r *foldRegion) ways() []string {
	var out []string
	for ; r != nil && !r.boundary; r = r.around {
		out = append(out, r.id)
	}
	return out
}

// leave ends the current way at the end of region r.
func (u *unfolder) leave(r *foldRegion) {
	if u.st.dead {
		return
	}
	if u.isSplit(r) {
		if u.inLoop != r.loops {
			u.fail(token.NoPos, "a pointer that depends on what a loop does")
		}
	} else {
		if r.label == "" {
			r.label = u.freshLabel()
		}
		u.emit(&foldNode{op: foldLeave, label: r.label})
	}
	r.exits = append(r.exits, u.st.clone())
	u.st.dead = true
}

// labelled runs code that can leave for the end of a new region.
func (u *unfolder) labelled(pos token.Pos, run func(r *foldRegion)) {
	r := u.enter(pos)
	defer func() { u.region = r.around }()
	if u.isSplit(r) {
		run(r)
		if !u.st.dead {
			r.exits = append(r.exits, u.st)
		}
		switch len(r.exits) {
		case 0:
		case 1:
			u.st = r.exits[0]
		default:
			u.fail(pos, "a pointer that depends on what a loop does")
		}
		return
	}
	out := u.out
	n := &foldNode{op: foldBlock}
	u.out = &n.body
	run(r)
	if !u.st.dead {
		r.exits = append(r.exits, u.st)
	}
	u.out = out
	n.label = r.label
	alive := u.st.dead
	u.st.dead = false
	u.emit(n)
	u.st.dead = alive
	if len(r.exits) != 0 {
		u.st = u.merge(r.exits, r.ways())
	}
}

// branch runs one of two ways, or both. leaves says whether one of them can jump
// out of a split region.
func (u *unfolder) branch(pos token.Pos, cond *foldValue, leaves bool, yes, no func()) {
	if u.st.dead {
		return
	}
	if cond.truth != nil {
		if constant.BoolVal(cond.truth) {
			yes()
		} else {
			no()
		}
		return
	}
	code := u.code(cond, pos)
	r := u.enter(pos)
	defer func() { u.region = r.around }()
	if leaves || u.isSplit(r) {
		// The code after a choice stays in one of its ways, so no region around it
		// can put code after them.
		if ways := r.around.ways(); slices.ContainsFunc(ways, func(id string) bool { return !u.split[id] }) {
			panic(foldSplit{ways})
		}
		if u.choose(code) {
			yes()
		} else {
			no()
		}
		return
	}
	out, start := u.out, u.st.clone()
	n := &foldNode{op: foldIf, code: code}
	u.emit(n)
	u.out = &n.body
	yes()
	first := u.st
	u.st, u.out = start, &n.els
	no()
	second := u.st
	u.out = out
	switch {
	case first.dead:
	case second.dead:
		u.st = first
	default:
		u.st = u.merge([]*foldState{first, second}, r.ways())
	}
}

// merge returns what is known where ways meet. A variable that holds a different
// pointer on one of them is lost.
func (u *unfolder) merge(states []*foldState, ways []string) *foldState {
	if len(states) == 1 {
		return states[0]
	}
	out := states[0].clone()
	for _, s := range states[1:] {
		for c, v := range s.vals {
			old := out.vals[c]
			switch {
			case old == nil:
				out.vals[c] = v
			default:
				out.vals[c] = u.meet(c, old, v, ways)
			}
		}
		for f, d := range s.defers {
			if !slices.Equal(d, out.defers[f]) {
				u.splitAt(ways)
			}
		}
		for f, d := range out.defers {
			if !slices.Equal(d, s.defers[f]) {
				u.splitAt(ways)
			}
		}
	}
	return out
}

func (u *unfolder) splitAt(ways []string) {
	if len(ways) == 0 {
		u.fail(token.NoPos, "a pointer or a deferred call that depends on what a loop does")
	}
	panic(foldSplit{ways})
}

func (u *unfolder) meet(c *foldCell, a, b *foldValue, ways []string) *foldValue {
	if same(a, b) {
		return a
	}
	if lockType(c.t) == "" && a.written() && b.written() {
		return u.self(c)
	}
	if a.kind == lostVal {
		return a
	}
	if b.kind == lostVal {
		return b
	}
	return &foldValue{kind: lostVal, t: c.t, ways: ways}
}

// self is the value of a variable of which nothing more is known.
func (u *unfolder) self(c *foldCell) *foldValue { return plainValue(c.t, foldCode{{v: c.name}}) }

// newCell makes variables for a value of type t. They have no value yet.
func (u *unfolder) newCell(t types.Type, name string) *foldCell {
	c := &foldCell{name: u.fresh(name), t: t}
	delete(u.fixed, c.name) // from a run that did not count
	if u.splits(t) {
		c.split = true
		for f := range structOf(t).Fields() {
			if f.Name() == "_" {
				c.fields = append(c.fields, nil)
				continue
			}
			c.fields = append(c.fields, u.newCell(f.Type(), name+"_"+f.Name()))
		}
	}
	return c
}

// splits reports whether a struct of type t has a variable for each field.
func (u *unfolder) splits(t types.Type) bool {
	s := structOf(t)
	if s == nil || lockType(t) != "" {
		return false
	}
	named, ok := types.Unalias(t).(*types.Named)
	return !ok || u.follows(named.Obj().Pkg())
}

// follows reports whether the rule can run the code of p here.
func (u *unfolder) follows(p *types.Package) bool {
	if p == nil {
		return false
	}
	if sameModule(u.names.root.Pkg(), p) {
		return true
	}
	host, _, _ := strings.Cut(p.Path(), "/")
	return u.outside && (strings.Contains(host, ".") || p.Path() == "log/slog")
}

func (u *unfolder) fresh(base string) string {
	if base == "_" || base == "" {
		base = "v"
	}
	for {
		u.seq++
		name := base + "_" + strconv.Itoa(u.seq) + u.suffix
		if u.names.scope[name] == nil {
			u.names.locals[name] = true
			return name
		}
	}
}

// freshLabel is fresh for the label of a region. Code inside a loop can be the first
// to leave a region around the loop, and only in the first of its runs. So its name
// must not depend on seq, which starts again with each run: another region could get
// the same label, and other variables another name.
func (u *unfolder) freshLabel() string {
	for {
		u.labels++
		name := "done_" + strconv.Itoa(u.labels)
		if u.names.scope[name] == nil {
			u.names.locals[name] = true
			return name
		}
	}
}

// lockType returns the name of t if it is a lock or a sync.Once. The value of such
// a variable is true while the code holds the lock, or when the call is done.
func lockType(t types.Type) string {
	named, ok := types.Unalias(t).(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync" {
		return ""
	}
	switch named.Obj().Name() {
	case "Mutex", "RWMutex", "Once":
		return named.Obj().Name()
	}
	return ""
}

func (u *unfolder) emit(n *foldNode) {
	if u.st.dead {
		return
	}
	if u.nodes++; u.nodes > maxFoldNodes {
		u.fail(token.NoPos, "too much code after the calls are written out")
	}
	*u.out = append(*u.out, n)
}
