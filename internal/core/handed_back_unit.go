package core

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// handedFunc is a function in the new form.
type handedFunc struct {
	resolvedAssertion bool // A concrete layout resolved an interface assertion.

	name    string
	forms   []form // of the receiver, if any, and the parameters
	results []heldResult
	back    []int         // the parameters that come before the results
	moves   map[int]moved // parameters that are a part of a result
	filled  map[int]bool
	needs   map[int]map[string]bool // see handed_back_owned.go
	keeps   map[int]map[string]bool
	given   map[int]map[string]bool
	busy    bool
	problem *handedError
}

// heldResult describes a result for the callers.
type heldResult struct {
	form
	fresh  bool            // No other slice shares its memory.
	owned  map[string]bool // the slices in it for which that holds
	alone  bool            // For a pointer: nothing else points to the struct.
	paired bool            // It is nil only if the last result is an error that is not.
	isNil  bool            // One more result follows, which says whether this one is nil.
	views  []part          // It shares memory with these parts of parameters.
	set    bool
}

type part struct {
	param int
	path  string
}

type moved struct {
	result int
	path   string
}

// slot is a variable of the source.
type handedSlot struct {
	obj      types.Object
	text     string // Go code for it, such as r or d.r
	form     form
	home     *handedSlot // the variable whose field it is now, or nil
	param    int         // its number, or -1
	inner    bool        // Something that the parameter points to has changed.
	own      bool        // The code has assigned to a field of the parameter.
	filled   bool        // The code has written to elements of the parameter.
	written  bool        // It has done so in place.
	extended bool        // The code appends to the parameter.
	isNil    string      // for a slice, a variable that says whether it is nil
	views    []*handedPlace
	shared   bool   // Another variable is the same pointer.
	first    string // its own name
	alone    bool   // for a pointer, nothing else points to the struct
	handed   bool   // A call has given it a new value.
	gone     bool   // The variable has no meaning any more.
}

func (s *handedSlot) root() *handedSlot {
	for s.home != nil {
		s = s.home
	}
	return s
}

// place is a part of a variable.
type handedPlace struct {
	slot    *handedSlot
	text    string
	form    form
	through bool // A pointer leads from the variable to it.
	loose   bool // That pointer is still one in the new code, so others can lead there too.
}

// owner is the variable that p is all of, if several names mean the same.
func (p *handedPlace) owner() *handedSlot {
	s := p.slot
	for s.home != nil && s.home.text == s.text {
		s = s.home
	}
	return s
}

// held is an expression in the new form.
type held struct {
	text string
	form form
	at   *handedPlace // nil if nothing else can use the value
	// literal says that text is a composite literal, so &text is Go code.
	literal bool
	fresh   bool
	owned   map[string]bool // for a new struct, the paths of its fresh slices
	nonNil  bool
	null    bool // It is the literal nil.
	isNil   string
	views   []*handedPlace
	moves   []move
	known   types.Object
	alone   bool
	window  *window
}

// window is a slice expression of a variable.
type window struct {
	base   *handedPlace
	lo, hi string // empty if left out
}

// move says that a variable is now the field path of a value.
type move struct {
	slot *handedSlot
	path string
}

type access struct {
	slot   *handedSlot
	change bool
	sealed bool // It is over before a later call.
}

// handedUnit writes one function.
type handedUnit struct {
	h      *handed
	src    *packageSource
	fn     *types.Func
	decl   *ast.FuncDecl
	out    *handedFunc
	args   map[*types.TypeParam]types.Type
	slots  map[types.Object]*handedSlot
	params []*handedSlot
	lines  *strings.Builder
	states map[types.Object]bool // variables for pointers that must hold the struct
	arrays map[types.Object]bool // arrays that the code takes slices of
	nils   map[types.Object]bool // slices that the code compares with nil
	stores map[types.Object]bool // slices with a write to an element
	// fresh has the slices whose memory no other slice shares.
	fresh     map[string]bool
	granted   map[string]part // see grant
	borrowed  map[string]int  // how many variables look into an array
	loops     []*handedLoop
	accesses  []access
	nonNil    map[*handedSlot]bool // errors that are not nil here
	madeNil   types.Object         // the error that this statement sets to nil
	knownNil  types.Object         // the error that the statement before it set to nil
	returns   []handedReturn
	asks      int // the results whose nil the caller needs, as bits
	named     []*handedSlot
	variables []*handedSlot // with code of their own
	depth     int
	undo      [][]undo // by block
	targets   []handedTarget
	steady    bool // Bounds of slices are variables or constants.
	guard     *guard
	late      *lateWrites
	changed   map[types.Object]bool // see assigned
}

// undo ends what a variable meant until the end of its block.
type undo struct {
	line    func() string // code that has to run, or nil
	restore func()
}

// handedTarget is a statement that break or continue can end.
type handedTarget struct {
	label string
	loop  bool
	depth int
	left  []flow // what the code knows where such a statement is
}

// guard is a pointer that the next statement compares with nil, through the
// error next to it.
type guard struct {
	slot  *handedSlot
	err   types.Object
	text  string
	pos   token.Pos
	owned map[string]bool
}

type handedLoop struct {
	filled, killed map[string]bool
	replaced       map[string]bool // slices that have become new ones
}

type handedReturn struct {
	texts map[int]string
	moves map[int]moved
}

func (u *handedUnit) fail(pos token.Pos, format string, args ...any) {
	panic(handedError{pos, fmt.Sprintf(format, args...)})
}

func (u *handedUnit) line(format string, args ...any) {
	fmt.Fprintf(u.lines, format+"\n", args...)
}

// aside returns the lines that f writes.
func (u *handedUnit) aside(f func()) string {
	old := u.lines
	u.lines = &strings.Builder{}
	defer func() { u.lines = old }()
	f()
	return u.lines.String()
}

func (u *handedUnit) typeOf(e ast.Expr) types.Type { return u.solid(u.src.info.TypeOf(e)) }

// solid puts type arguments in the place of type parameters.
func (u *handedUnit) solid(t types.Type) types.Type {
	if len(u.args) == 0 || t == nil {
		return t
	}
	return substitute(t, u.args)
}

// instance returns the function in the new form for arguments with these forms.
// asks has a bit for each slice result whose caller compares it with nil.
func (h *handed) instance(f *types.Func, forms []form, targs []types.Type, asks int, pos token.Pos) *handedFunc {
	key := fmt.Sprintf("%p:%d", f, asks)
	for _, a := range forms {
		key += ";" + a.key(h)
	}
	for _, t := range targs {
		key += "[" + h.typeName(t)
	}
	if out := h.funcs[key]; out != nil {
		if out.busy {
			panic(handedError{pos, "recursive call that changes its arguments"})
		}
		if out.problem != nil {
			panic(*out.problem)
		}
		return out
	}
	if len(h.funcs) >= maxHanded {
		panic(handedError{pos, "too many functions that change their arguments"})
	}
	src, decl := h.table.declaration(f)
	if decl == nil || decl.Body == nil {
		panic(handedError{pos, "call of " + f.FullName() + ", whose code is not Go code"})
	}
	out := &handedFunc{forms: forms, busy: true}
	h.funcs[key] = out
	out.name = f.Name()
	if f != h.root {
		out.name = h.name(f.Name())
	}
	params := typeParameters(f)
	if len(params) != len(targs) {
		panic(handedError{pos, "generic function without type arguments"})
	}
	states := map[types.Object]bool{}
	defer func() {
		out.busy = false
		if r := recover(); r != nil {
			problem, ok := r.(handedError)
			if ok {
				out.problem = &problem
			}
			panic(r)
		}
	}()
	for range 32 {
		u := &handedUnit{h: h, src: src, fn: f, decl: decl, out: out, args: map[*types.TypeParam]types.Type{}, slots: map[types.Object]*handedSlot{}, lines: &strings.Builder{}, states: states, fresh: map[string]bool{}, granted: map[string]part{}, borrowed: map[string]int{}, nonNil: map[*handedSlot]bool{}, asks: asks}
		for i, p := range params {
			u.args[p] = targs[i]
		}
		if text, ok := u.try(); ok {
			h.decls = append(h.decls, text)
			return out
		}
	}
	panic(handedError{pos, "too many variables for pointers"})
}

// try writes the function. It is false if the function has to start again with
// another entry in states.
func (u *handedUnit) try() (text string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if _, again := r.(handedAgain); !again {
				panic(r)
			}
			text, ok = "", false
		}
	}()
	return u.function(), true
}

func (u *handedUnit) function() string {
	u.look()
	sig := u.fn.Signature()
	*u.out = handedFunc{name: u.out.name, forms: u.out.forms, busy: true, moves: map[int]moved{}, filled: map[int]bool{}, keeps: map[int]map[string]bool{}, given: map[int]map[string]bool{}}
	u.out.results = make([]heldResult, sig.Results().Len())
	for i := range u.out.results {
		r := &u.out.results[i]
		r.fresh, r.paired, r.alone = true, true, true
		r.isNil = u.asks&(1<<i) != 0
	}
	// The variables of a method are the receiver and the parameters.
	var names []*ast.Ident
	for _, list := range []*ast.FieldList{u.decl.Recv, u.decl.Type.Params} {
		if list == nil {
			continue
		}
		for _, field := range list.List {
			if len(field.Names) == 0 {
				names = append(names, nil)
			}
			names = append(names, field.Names...)
		}
	}
	var header []string
	for i, f := range u.out.forms {
		s := &handedSlot{form: f, param: i}
		base := "v"
		if names[i] != nil {
			s.obj = u.src.info.Defs[names[i]]
			base = names[i].Name
		}
		if s.obj != nil {
			u.slots[s.obj] = s
			if u.arrays[s.obj] {
				u.fail(names[i].Pos(), "slice of an array parameter")
			}
		}
		u.params = append(u.params, s)
		if f.kind == knownForm {
			continue
		}
		s.text = u.h.name(base)
		if u.fn == u.h.root && token.IsIdentifier(base) && base != "_" && types.Universe.Lookup(base) == nil && !strings.Contains(base, "_") {
			s.text = base
		}
		s.first = s.text
		u.variables = append(u.variables, s)
		u.grant(s)
		if _, ok := f.t.Underlying().(*types.Slice); ok && f.kind == plainForm {
			u.fresh[s.text] = u.fn != u.h.root || u.h.own[i]
		}
		t := u.h.text(f)
		if i == len(u.out.forms)-1 && sig.Variadic() {
			t = "..." + u.h.typeName(f.t.Underlying().(*types.Slice).Elem())
		}
		header = append(header, s.text+" "+t)
	}
	if u.decl.Type.Results != nil {
		for _, field := range u.decl.Type.Results.List {
			for _, id := range field.Names {
				o := u.src.info.Defs[id]
				t := u.solid(u.src.info.TypeOf(field.Type))
				f := u.h.emptyForm(t, nil, id.Pos())
				if o != nil && u.arrays[o] {
					f = form{kind: listForm, t: t}
				}
				s := u.declare(o, f, id.Name)
				u.line("var %s %s = %s", s.text, u.h.text(f), u.h.zero(f, id.Pos()))
				u.named = append(u.named, s)
			}
		}
	}
	if ended := u.block(u.decl.Body.List); !ended && sig.Results().Len() == 0 {
		u.ret(nil, u.decl.Body.End())
	} else if !ended {
		u.line("panic(\"unreachable\")")
	}
	return u.finish(header)
}

// finish puts the parameters that the function hands back into its returns.
func (u *handedUnit) finish(header []string) string {
	body := u.lines.String()
	own := ""
	for i, s := range u.params {
		_, isMoved := u.out.moves[i]
		for _, r := range u.returns {
			if m, ok := r.moves[i]; ok != isMoved || ok && m != u.out.moves[i] {
				u.fail(u.decl.Pos(), "%s returns its argument in some cases only", u.fn.Name())
			}
		}
		if s.filled && (s.extended || u.assigned(s.obj)) {
			u.fail(u.decl.Pos(), "%s fills a slice and changes its length", u.fn.Name())
		}
		if s.inner && s.own {
			u.fail(u.decl.Pos(), "%s changes its own copy of a struct and what the struct points to", u.fn.Name())
		}
		changed := s.inner || s.filled
		if s.form.kind == structForm || s.form.kind == stateForm {
			for _, r := range u.returns {
				changed = changed || r.texts[i] != s.text // It has become a part of something else.
			}
		}
		if isMoved || !changed {
			continue
		}
		if u.fn == u.h.root && u.h.own[i] && s.filled {
			// Nobody looks at the inputs of a rule when it is done.
			u.h.wrote = true
			own += u.ownCopy(s)
			continue
		}
		u.out.back = append(u.out.back, i)
		u.out.filled[i] = s.filled
	}
	for n, r := range u.returns {
		var tail []string
		for _, i := range u.out.back {
			if r.texts[i] == "" {
				u.fail(u.decl.Pos(), "%s loses its argument", u.fn.Name())
			}
			tail = append(tail, r.texts[i])
		}
		text := strings.Join(tail, ", ")
		mark := fmt.Sprintf("\x00%d\x00", n)
		if text != "" && !strings.Contains(body, mark+"\n") {
			text += ", "
		}
		body = strings.Replace(body, mark, text, 1)
	}
	// The models want an error to be the last result.
	var results []string
	copies := own
	for _, i := range u.out.back {
		s := u.params[i]
		results = append(results, u.h.text(s.form))
		copies += u.ownCopy(s)
	}
	for i, r := range u.out.results {
		if !r.set {
			r.form = plain(u.solid(u.fn.Signature().Results().At(i).Type()))
			u.out.results[i] = r
		}
		if r.kind == knownForm {
			continue
		}
		results = append(results, u.h.text(r.form))
		if r.isNil {
			results = append(results, "bool")
		}
	}
	return fmt.Sprintf("func %s(%s) (%s) {\n%s%s}\n", u.out.name, strings.Join(header, ", "), strings.Join(results, ", "), copies, u.split(body))
}

// ownCopy copies the slice s at the start of the function if the code writes to
// its elements in place, which the models allow for a new slice only.
func (u *handedUnit) ownCopy(s *handedSlot) string {
	if !s.written {
		return ""
	}
	return fmt.Sprintf("%s = %s\n", s.text, u.h.copyOf(u.h.text(s.form), s.text))
}

// look finds the variables that need a special form.
func (u *handedUnit) look() {
	u.arrays, u.nils, u.stores = map[types.Object]bool{}, map[types.Object]bool{}, map[types.Object]bool{}
	info := u.src.info
	store := func(e ast.Expr) {
		if x, ok := ast.Unparen(e).(*ast.IndexExpr); ok {
			if id, ok := ast.Unparen(x.X).(*ast.Ident); ok {
				u.stores[info.Uses[id]] = true
			}
		}
	}
	ast.Inspect(u.decl.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				store(e)
			}
		case *ast.IncDecStmt:
			store(x.X)
		case *ast.SliceExpr:
			if id, ok := ast.Unparen(x.X).(*ast.Ident); ok && isArrayType(u.typeOf(id)) {
				u.arrays[info.Uses[id]] = true
			}
		case *ast.BinaryExpr:
			for _, pair := range [][2]ast.Expr{{x.X, x.Y}, {x.Y, x.X}} {
				if id, ok := ast.Unparen(pair[0]).(*ast.Ident); ok && info.Types[pair[1]].IsNil() {
					if _, ok := u.typeOf(id).Underlying().(*types.Slice); ok {
						u.nils[info.Uses[id]] = true
					}
				}
			}
		}
		return true
	})
	if u.asks == 0 && len(u.nils) == 0 {
		return
	}
	// Such a slice can come from another variable.
	from := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return false
		}
		v, ok := info.Uses[id].(*types.Var)
		if !ok || u.nils[v] {
			return false
		}
		_, list := u.solid(v.Type()).Underlying().(*types.Slice)
		if list {
			u.nils[v] = true
		}
		return list
	}
	results := u.fn.Signature().Results()
	for i := range results.Len() {
		if v := results.At(i); u.asks&(1<<i) != 0 && v.Name() != "" {
			u.nils[v] = true
		}
	}
	for more := true; more; {
		more = false
		ast.Inspect(u.decl.Body, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.ReturnStmt:
				for i, e := range x.Results {
					if len(x.Results) == results.Len() && u.asks&(1<<i) != 0 && from(e) {
						more = true
					}
				}
			case *ast.AssignStmt:
				for i, e := range x.Lhs {
					if id, ok := ast.Unparen(e).(*ast.Ident); ok && len(x.Lhs) == len(x.Rhs) && u.nils[info.ObjectOf(id)] && from(x.Rhs[i]) {
						more = true
					}
				}
			}
			return true
		})
	}
}

// declare makes a slot for a variable of the source.
func (u *handedUnit) declare(o types.Object, f form, base string) *handedSlot {
	s := &handedSlot{obj: o, form: f, param: -1, text: u.h.name(base)}
	if f.kind == knownForm {
		s.text = ""
	}
	if o != nil {
		u.slots[o] = s
	}
	s.first = s.text
	u.variables = append(u.variables, s)
	return s
}

// ret writes a return statement.
func (u *handedUnit) ret(values []held, pos token.Pos) {
	r := handedReturn{texts: map[int]string{}, moves: map[int]moved{}}
	var texts []string
	users := map[*handedSlot]int{} // how many results share memory with a variable
	for _, v := range values {
		of := map[*handedSlot]bool{}
		for _, p := range append(v.views[:len(v.views):len(v.views)], v.at) {
			if p != nil && sharesMemory(v.form.t) && !of[p.slot.root()] {
				of[p.slot.root()] = true
				users[p.slot.root()]++
			}
		}
	}
	for i, v := range values {
		out := &u.out.results[i]
		t := u.solid(u.fn.Signature().Results().At(i).Type())
		var text string
		var f form
		if v.null {
			text, f = "nil", plain(t) // Another return says which form it has.
		} else {
			text, f = u.result(v, t, i, pos)
			if out.set && !u.h.same(out.form, f) {
				u.fail(pos, "%s returns different kinds of values", u.fn.Name())
			}
			out.form, out.set = f, true
			out.alone = out.alone && (v.form.kind == stateForm || v.alone)
		}
		if _, ok := t.Underlying().(*types.Slice); ok {
			if v.at != nil && !u.isFresh(v.at) && !v.null {
				out.fresh = false
			} else if v.at == nil && !v.fresh && !v.null && len(v.views) == 0 {
				out.fresh = false
			}
			if v.at != nil && (v.at.slot.root().param >= 0 || v.at.text != v.at.slot.text) {
				out.fresh = false
			}
			if v.at != nil && users[v.at.slot.root()] > 1 {
				out.fresh = false
			}
			for _, p := range v.views {
				out.fresh = out.fresh && users[p.slot.root()] == 1
				u.view(out, p, pos)
			}
		} else if len(v.views) != 0 {
			u.fail(pos, "%s returns a value that shares memory", u.fn.Name())
		}
		if !v.null && (f.kind == stateForm || f.kind == structForm || isPointerType(t)) {
			owned := v.owned
			if v.at != nil {
				var given map[string]bool
				owned, given = u.kept(v.at.text)
				for path := range given {
					delete(owned, path)
				}
			}
			if out.owned == nil {
				out.owned = map[string]bool{}
				clonePaths(owned, "", out.owned)
			} else {
				out.owned = intersect(out.owned, owned)
			}
		}
		if v.null && isPointerType(t) {
			last := values[len(values)-1]
			if i == len(values)-1 || !last.nonNil {
				out.paired = false
			}
		} else if !v.nonNil {
			out.paired = false
		}
		for _, m := range v.moves {
			if at := m.slot.param; at >= 0 {
				if _, twice := r.moves[at]; twice {
					u.fail(pos, "argument in two results")
				}
				r.moves[at] = moved{i, m.path}
			}
			for _, p := range u.params {
				if p != m.slot && p.root() == m.slot {
					r.moves[p.param] = moved{i, m.path + strings.TrimPrefix(p.text, m.slot.text)}
				}
			}
		}
		if v.at != nil && f.linear() {
			s := v.at.owner()
			if s.home != nil || s.text != v.at.text {
				u.fail(pos, "return of a part of a struct that changes")
			}
			if s.param >= 0 {
				if _, twice := r.moves[s.param]; twice {
					u.fail(pos, "argument in two results")
				}
				r.moves[s.param] = moved{i, ""}
			}
			for _, p := range u.params {
				if p.home != nil && p.root() == s {
					r.moves[p.param] = moved{i, strings.TrimPrefix(p.text, s.text)}
				}
			}
		}
		if f.kind == knownForm {
			continue
		}
		texts = append(texts, text)
		if out.isNil {
			switch {
			case v.null:
				texts = append(texts, "true")
			case v.isNil != "":
				texts = append(texts, v.isNil)
			case v.nonNil:
				texts = append(texts, "false")
			default:
				u.fail(pos, "slice that may be nil")
			}
		}
	}
	for i, p := range u.params {
		if !p.root().gone {
			r.texts[i] = p.text
		}
		keeps, given := u.kept(p.text)
		// What a result shares is no longer the only name for its memory.
		for _, v := range values {
			for _, at := range append(v.views[:len(v.views):len(v.views)], v.at) {
				if at != nil && sharesMemory(v.form.t) && v.form.kind != stateForm {
					for path := range keeps {
						if text := p.text + path; text == at.text || strings.HasPrefix(text, at.text+".") {
							delete(keeps, path)
						}
					}
				}
			}
		}
		if len(u.returns) == 0 {
			u.out.keeps[i], u.out.given[i] = keeps, given
		} else {
			u.out.keeps[i] = intersect(u.out.keeps[i], keeps)
			clonePaths(given, "", u.out.given[i])
		}
	}
	if len(u.returns) == 0 {
		u.out.moves = r.moves
	}
	u.line("return \x00%d\x00%s", len(u.returns), strings.Join(texts, ", "))
	u.returns = append(u.returns, r)
}

// view notes that a result shares memory with p.
func (u *handedUnit) view(out *heldResult, p *handedPlace, pos token.Pos) {
	s := p.slot
	if s.param < 0 {
		if s.root().param >= 0 {
			u.fail(pos, "result that shares memory with a variable")
		}
		return // The variable is gone after the call.
	}
	out.fresh = false
	v := part{s.param, strings.TrimPrefix(p.text, s.text)}
	if !slices.Contains(out.views, v) {
		out.views = append(out.views, v)
	}
}

// result converts v for the result i.
func (u *handedUnit) result(v held, t types.Type, i int, pos token.Pos) (string, form) {
	switch v.form.kind {
	case knownForm:
		if v.form.truth != nil {
			return u.plain(v, t, pos), plain(t)
		}
		return "", v.form
	case stateForm:
		if !isPointerType(t) && !keepsForm(v, t) {
			return u.plain(v, t, pos), plain(t)
		}
		if isPointerType(t) && (u.fn == u.h.root || u.mayBeNil(i)) {
			if v.at != nil && v.at.slot.param >= 0 {
				u.fail(pos, "%s returns its argument or nil", u.fn.Name())
			}
			f := form{t: t, layout: v.form.layout}
			if len(v.moves) != 0 {
				u.fail(pos, "%s returns its argument or nil", u.fn.Name())
			}
			return u.address(v), f
		}
		return v.text, v.form
	case structForm:
		return v.text, v.form
	case plainForm:
		if v.form.layout != nil {
			return v.text, v.form
		}
	}
	return u.plain(v, t, pos), plain(t)
}

// mayBeNil reports whether the source returns nil or another call for a result.
func (u *handedUnit) mayBeNil(i int) bool {
	found := false
	n := u.fn.Signature().Results().Len()
	ast.Inspect(u.decl.Body, func(node ast.Node) bool {
		switch x := node.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			switch {
			case len(x.Results) != n:
				found = true
			case u.src.info.Types[x.Results[i]].IsNil():
				found = true
			case n > 1:
				// With an error next to it, callers expect a pointer.
			}
		}
		return true
	})
	return found
}

// address writes a pointer to a struct that nothing else changes.
func (u *handedUnit) address(v held) string {
	if v.literal {
		return "&" + v.text
	}
	name := u.h.name("p")
	u.line("%s := %s", name, v.text)
	return "&" + name
}

// keepsForm reports whether an interface of type t needs to know what v holds.
func keepsForm(v held, t types.Type) bool {
	i, ok := t.Underlying().(*types.Interface)
	if !ok {
		return true
	}
	if v.form.linear() && v.form.layout != nil && v.form.layout.linear {
		return true
	}
	if v.at != nil {
		return true
	}
	return i.NumMethods() != 0 && !types.Identical(t, types.Universe.Lookup("error").Type())
}

// plain writes v for code that expects a value as in the source.
func (u *handedUnit) plain(v held, t types.Type, pos token.Pos) string {
	switch v.form.kind {
	case plainForm:
		if v.form.layout == nil {
			return v.text
		}
	case listForm:
		return u.arrayValue(v, pos)
	case knownForm:
		if v.form.truth != nil {
			return v.form.truth.ExactString()
		}
		return u.h.object(v.form.known)
	case stateForm:
		if v.form.layout == nil && v.at == nil {
			return u.address(v)
		}
	}
	u.fail(pos, "other use of a struct that changes")
	return ""
}

// arrayValue writes the array for a slice that stands for one.
func (u *handedUnit) arrayValue(v held, pos token.Pos) string {
	n := v.form.t.Underlying().(*types.Array).Len()
	if n > 64 {
		u.fail(pos, "copy of a long array")
	}
	text := v.text
	if v.at == nil {
		text = u.temp(v.text)
	}
	parts := make([]string, n)
	for i := range parts {
		parts[i] = fmt.Sprintf("%s[%d]", text, i)
	}
	return u.h.typeName(v.form.t) + "{" + strings.Join(parts, ", ") + "}"
}

func (u *handedUnit) temp(text string) string {
	name := u.h.name("t")
	u.line("%s := %s", name, text)
	return name
}

// isFresh reports whether a call may fill the slice or array at p.
func (u *handedUnit) isFresh(p *handedPlace) bool {
	if p.form.kind == listForm {
		return u.borrowed[p.text] == 0
	}
	return u.isAlone(p.text)
}

// isAlone reports whether nothing else shares the memory of the slice at text. A
// loop that relies on this may not change it, see loop.
func (u *handedUnit) isAlone(text string) bool {
	if !u.fresh[text] {
		return false
	}
	for _, l := range u.loops {
		l.filled[text] = true
	}
	return true
}

// kill notes that something else may share the memory of the slices in p.
func (u *handedUnit) kill(p *handedPlace) {
	if p == nil {
		return
	}
	at := pathOf(p.text)
	for text := range u.fresh {
		if text == at || strings.HasPrefix(text, at+".") {
			delete(u.fresh, text)
			u.killed(text)
		}
	}
}

// pathOf returns the text that fields of the place at text begin with. They are
// p.Xs, also if the place is (*p).
func pathOf(text string) string {
	if inner, ok := strings.CutPrefix(text, "(*"); ok {
		if inner, ok := strings.CutSuffix(inner, ")"); ok {
			return inner
		}
	}
	return text
}

func (u *handedUnit) killed(text string) {
	for _, l := range u.loops {
		l.killed[text] = true
	}
}

// change notes that a part of a variable gets a new value.
func (u *handedUnit) change(p *handedPlace, throughPointer bool, pos token.Pos) {
	root := p.slot.root()
	if root.gone {
		u.fail(pos, "use of a struct that is a part of another one")
	}
	u.touch(p.slot, true, pos)
	for s := p.slot; s != nil; s = s.home {
		if s.param < 0 {
			continue
		}
		switch s.form.kind {
		case stateForm:
			s.inner = true
		case structForm:
			if throughPointer {
				s.inner = true
			} else {
				s.own = true
			}
		default:
			if !throughPointer {
				s.own = true
			}
		}
	}
	// Parameters that have become a part of this variable change with it.
	for _, s := range u.params {
		if s != root && s.home != nil && s.root() == root {
			s.inner = true
		}
	}
}

// touch notes a read or a change of a variable in the current statement. Go
// leaves open whether a read comes before a call in the same statement.
func (u *handedUnit) touch(s *handedSlot, change bool, pos token.Pos) {
	s = s.root()
	for _, a := range u.accesses {
		if a.slot == s && (a.change && !change || change && !a.change && !a.sealed) {
			u.fail(pos, "statement that reads and changes %s", s.text)
		}
	}
	u.accesses = append(u.accesses, access{slot: s, change: change})
}

// seal ends the reads since n. The code has run before what follows.
func (u *handedUnit) seal(n int) {
	for i := n; i < len(u.accesses); i++ {
		u.accesses[i].sealed = true
	}
}

// known values

func truth(v bool) held {
	return held{text: fmt.Sprint(v), form: form{kind: knownForm, t: types.Typ[types.Bool], truth: constant.MakeBool(v)}}
}

// constantText writes a constant of the type t.
func (u *handedUnit) constantText(v constant.Value, t types.Type, pos token.Pos) string {
	var text string
	switch v.Kind() {
	case constant.Bool, constant.Int:
		text = v.ExactString()
	case constant.String:
		text = fmt.Sprintf("%q", constant.StringVal(v))
	case constant.Float:
		if i := constant.ToInt(v); i.Kind() == constant.Int {
			text = i.ExactString()
		} else {
			num, den := constant.Num(v), constant.Denom(v)
			if num.Kind() != constant.Int || den.Kind() != constant.Int {
				u.fail(pos, "constant that is not exact")
			}
			text = num.ExactString() + ".0/" + den.ExactString() + ".0"
		}
	default:
		u.fail(pos, "complex constant")
	}
	if b, ok := t.(*types.Basic); ok && b.Info()&types.IsUntyped != 0 {
		return "(" + text + ")"
	}
	if types.IsInterface(t) {
		return "(" + text + ")"
	}
	return u.h.typeName(t) + "(" + text + ")"
}
