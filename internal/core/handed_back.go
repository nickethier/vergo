package core

import (
	"cmp"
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

// A parser changes things that belong to its caller: the position of a reader,
// a buffer that a call fills, or the error that a decoder keeps.
//
//	func readSize(r io.Reader) (uint32, error) {
//		var b [4]byte
//		_, err := io.ReadFull(r, b[:])
//		return binary.BigEndian.Uint32(b[:]), err
//	}
//
// The models have at most one struct that a function writes to, and no slice.
// But a function can also take such things as values and hand them back:
//
//	func readSize(r reader) (uint32, error, reader)
//
// For a root that has no other model, this file writes the functions that the
// root calls again in that form, as Go code in one package. The type checker
// checks the result, and nothing after that knows where it came from.
//
// Both programs do the same if each struct and each buffer that changes has one
// name at a time. The code makes sure of that:
//
//   - A variable for a pointer holds the struct itself, see handedSlot. If the pointer
//     moves into another struct, as in single{r}, the variable r means the field
//     of that struct from then on.
//   - A call may fill a slice only if no other slice shares its memory, see fresh
//     and views.
//   - A call that changes something runs before the rest of its statement, which
//     must not look at the same thing.
//
// Whatever does not fit these rules stops the rewrite, and the root stays
// without a model.

// maxHanded bounds the functions that one root gets in this form.
const maxHanded = 200

// handedError says why there is no such form.
type handedError struct {
	pos token.Pos
	msg string
}

// handedAgain starts a function again with one more variable as a struct.
type handedAgain struct{}

// handedRoot tries to model f in the form above. It returns nil if there is
// nothing to change.
func (g *graph) handedRoot(f *ssa.Function) (*Program, error) {
	obj, ok := f.Object().(*types.Func)
	table := g.errors.sources
	if !ok || table == nil || g.owned || g.unknown != nil || g.linked || f.Parent() != nil || f.Synthetic != "" || len(typeParameters(obj)) != 0 || obj.Signature().Recv() != nil || !table.changesArguments(obj) {
		return nil, nil
	}
	var first error
	// Without copies, a buffer that a reader fills is a part of the data.
	for _, copies := range []bool{false, true} {
		h := &handed{table: table, prog: f.Prog, root: obj, copies: copies, nils: g.nilLists, funcs: map[string]*handedFunc{}, layouts: map[string]*layout{}, named: map[string]int{}, lists: map[*types.Var]bool{}, scope: map[string]types.Object{}, real: map[types.Object]types.Object{}, objects: map[types.Object]string{}, module: table.changing(obj)}
		if g.rule {
			h.own = ownLists(obj.Signature().Params())
		}
		fn, pkg, err := h.rewrite(types.SizesFor("gc", map[int]string{32: "386", 64: "amd64"}[g.bits]))
		if fn == nil {
			return nil, err
		}
		next := g.fresh()
		next.rule, next.owned = g.rule, true
		src := table.packages[pkg]
		g.errors.code.own.copies = append(g.errors.code.own.copies, func() { g.errors.releaseCopy(f.Prog, pkg, src) })
		p, err := next.known(fn)
		delete(table.packages, pkg)
		if err == nil {
			return p, nil
		}
		first = cmp.Or(first, err)
		if !h.lent {
			break
		}
	}
	return nil, first
}

type handed struct {
	table   *sourceTable
	prog    *ssa.Program
	root    *types.Func
	own     map[int]bool // slices that a rule gets and may write to, see ownLists
	wrote   bool         // The root writes to one of them.
	copies  bool         // Buffers get copies of the data.
	nils    bool         // The model says which lists are nil, see copyOf.
	lent    bool         // A buffer is a part of the data.
	funcs   map[string]*handedFunc
	layouts map[string]*layout
	named   map[string]int
	lists   map[*types.Var]bool // array fields that code takes slices of
	module  map[*types.Func]bool
	decls   []string
	// The code uses types, functions and variables of other packages by names of
	// its own. The type checker finds a stand-in for each in scope.
	scope   map[string]types.Object
	real    map[types.Object]types.Object
	objects map[types.Object]string
	aliases []aliasName
	stands  map[string]string // see handed_back_readers.go
	locals  map[string]bool   // the variables of unfolded code
}

type aliasName struct {
	t    types.Type
	name string
}

// rewrite returns the root in its new package, or nil.
func (h *handed) rewrite(sizes types.Sizes) (fn *ssa.Function, pkg *types.Package, err error) {
	defer func() {
		if r := recover(); r != nil {
			problem, ok := r.(handedError)
			if !ok {
				panic(r)
			}
			fn, err = nil, &instructionError{position: h.prog.Fset.PositionFor(problem.pos, false), code: "unsupported_operation", message: problem.msg, feature: FeaturePointer}
		}
	}()
	h.findLists()
	sig := h.root.Signature()
	forms := make([]form, sig.Params().Len())
	for i := range forms {
		forms[i] = plain(sig.Params().At(i).Type())
	}
	h.instance(h.root, forms, nil, 0, h.root.Pos())
	// A failed comma-ok assertion can eliminate the only call that would
	// have changed the reader. Keep that specialization even without a write.
	if len(h.stands) == 0 && !h.wrote && !slices.ContainsFunc(slices.Collect(maps.Values(h.funcs)), func(f *handedFunc) bool {
		return len(f.back) != 0 || f.problem == nil && f.resolvedAssertion
	}) {
		return nil, nil, nil // The code is as before.
	}
	pkg = types.NewPackage(h.root.Pkg().Path(), h.root.Pkg().Name())
	for _, name := range sortedKeys(h.scope) {
		pkg.Scope().Insert(h.scope[name])
	}
	source := "package " + pkg.Name() + "\n\n" + strings.Join(h.decls, "\n")
	file, err := parser.ParseFile(h.prog.Fset, "vergo-handed-back.go", source, parser.SkipObjectResolution)
	if err != nil {
		return nil, nil, fmt.Errorf("rewritten code: %w", err)
	}
	h.markCopies(file)
	info := newInfo()
	config := types.Config{Importer: packageImporter{}, Sizes: sizes, GoVersion: h.root.Pkg().GoVersion(), Error: func(problem error) {
		if e, ok := problem.(types.Error); err == nil && (!ok || !e.Soft) {
			err = fmt.Errorf("rewritten code: %w", problem)
		}
	}}
	_ = types.NewChecker(&config, h.prog.Fset, pkg, info).Files([]*ast.File{file})
	if err != nil {
		return nil, nil, err
	}
	for id, o := range info.Uses {
		if real := h.real[o]; real != nil {
			info.Uses[id] = real
		}
	}
	made, ok := pkg.Scope().Lookup(h.root.Name()).(*types.Func)
	if !ok || !types.Identical(made.Signature(), sig) {
		return nil, nil, fmt.Errorf("%s: rewritten code has another signature", h.root.Name())
	}
	h.table.packages[pkg] = &packageSource{info: info, syntax: []*ast.File{file}, temporary: true}
	if p := h.prog.CreatePackage(pkg, []*ast.File{file}, info, false); !builds(p) {
		delete(h.table.packages, pkg)
		return nil, nil, nil
	}
	return h.prog.FuncValue(made), pkg, nil
}

// copyOf returns code that copies the slice text, which has the type list. Go's
// append gives nil for an empty slice, also if that one is not nil. The code that
// the copy stands for has no copy, so the model must keep whether it is nil. The
// parentheses mark such a copy for markCopies.
func (h *handed) copyOf(list, text string) string {
	if h.nils {
		return "(append)(" + list + "(nil), " + text + "...)"
	}
	return "append(" + list + "(nil), " + text + "...)"
}

// noneOf returns an empty new slice that is nil only if the slice text is, or to
// which the code appends the first elements of text, up to end.
func (h *handed) noneOf(list, text, end string) string {
	if end == "" && !h.nils {
		return list + "(nil)"
	}
	return h.copyOf(list, text+"[:"+cmp.Or(end, "0")+"]")
}

func (h *handed) markCopies(file *ast.File) {
	if !h.nils {
		return
	}
	ast.Inspect(file, func(n ast.Node) bool {
		if call, ok := n.(*ast.CallExpr); ok {
			if p, ok := call.Fun.(*ast.ParenExpr); ok {
				if id, ok := p.X.(*ast.Ident); ok && id.Name == "append" {
					h.table.keepsNil[call.Lparen] = true
				}
			}
		}
		return true
	})
}

func sortedKeys[V any](m map[string]V) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	slices.Sort(out)
	return out
}

// formKind says how the new code holds a value.
type formKind uint8

const (
	plainForm  formKind = iota // like the source, or a pointer to a struct with a new layout
	stateForm                  // a pointer in the source, and what it points to in the new code
	structForm                 // a struct with a new layout
	listForm                   // an array in the source, and a slice of its length in the new code
	knownForm                  // a package variable or a constant that the code always has here
)

// form is a type of the source with the way in which the new code holds it.
type form struct {
	kind   formKind
	t      types.Type // in the source; for stateForm, what the pointer leads to
	layout *layout    // nil if the struct is as in the source
	known  types.Object
	truth  constant.Value
	hides  bool // The source has it in an interface.
	size   bool // It is a whole number above zero, for a call that may return nil.
}

func plain(t types.Type) form { return form{t: t} }

// layout is a struct type of the source, declared again with other fields.
type layout struct {
	key    string
	name   string
	t      types.Type
	fields []form
	linear bool // A field holds something that must have only one name.
}

func (f form) key(h *handed) string {
	out := strconv.Itoa(int(f.kind)) + ":" + h.typeName(f.t)
	if f.layout != nil {
		out += "/" + f.layout.name
	}
	if f.known != nil {
		out += "=" + f.known.Pkg().Path() + "." + f.known.Name()
	}
	if f.size {
		out += "+"
	}
	if f.truth != nil {
		out += "=" + f.truth.ExactString()
	}
	return out
}

func (h *handed) same(a, b form) bool {
	a.hides, b.hides, a.size, b.size = false, false, false, false
	return a.key(h) == b.key(h)
}

// linear reports whether two copies of the value would share something that
// changes.
func (f form) linear() bool {
	return f.kind == stateForm || f.kind == structForm && f.layout.linear || f.kind == plainForm && f.layout != nil
}

// text is the type in the new code.
func (h *handed) text(f form) string {
	switch f.kind {
	case listForm:
		return "[]" + h.typeName(f.t.Underlying().(*types.Array).Elem())
	case plainForm:
		if f.layout != nil {
			return "*" + f.layout.name
		}
	}
	if f.layout != nil {
		return f.layout.name
	}
	return h.typeName(f.t)
}

// pointee is what a stateForm holds, as a form of its own.
func (f form) pointee() form {
	if f.layout != nil {
		return form{kind: structForm, t: f.t, layout: f.layout}
	}
	return plain(f.t)
}

// fresh names are not in the source, so nothing can hide them.
func (h *handed) name(base string) string {
	if base == "_" || base == "" {
		base = "v"
	}
	for {
		h.named[base]++
		if name := base + "_" + strconv.Itoa(h.named[base]); !h.locals[name] {
			return name
		}
	}
}

// typeName returns a name for a type of the source.
func (h *handed) typeName(t types.Type) string {
	t = types.Unalias(t)
	if b, ok := t.(*types.Basic); ok && b.Kind() != types.UnsafePointer && b.Kind() != types.UntypedNil {
		return types.Default(b).String()
	}
	for _, a := range h.aliases {
		if types.Identical(a.t, t) {
			return a.name
		}
	}
	base := "type"
	if named, ok := t.(*types.Named); ok {
		base = named.Obj().Name()
	}
	name := h.name(base)
	h.aliases = append(h.aliases, aliasName{t, name})
	h.scope[name] = types.NewTypeName(token.NoPos, nil, name, t)
	return name
}

// object returns a name for a package function or variable of the source.
func (h *handed) object(o types.Object) string {
	if name := h.objects[o]; name != "" {
		return name
	}
	name := h.name(o.Name())
	var stand types.Object
	switch o := o.(type) {
	case *types.Func:
		stand = types.NewFunc(token.NoPos, nil, name, o.Signature())
	case *types.Var:
		stand = types.NewVar(token.NoPos, nil, name, o.Type())
	default:
		panic(handedError{o.Pos(), "use of " + o.Name()})
	}
	h.objects[o] = name
	h.scope[name], h.real[stand] = stand, o
	return name
}

// structOf returns the struct type behind a type that has fields.
func structOf(t types.Type) *types.Struct {
	if t == nil {
		return nil
	}
	s, _ := t.Underlying().(*types.Struct)
	return s
}

// fieldForm returns how a struct in the form f holds its field i.
func (f form) field(i int) form {
	if f.layout != nil {
		return f.layout.fields[i]
	}
	return plain(structOf(f.t).Field(i).Type())
}

// layoutOf declares a struct type again if one of its fields is not plain, or if
// the new package cannot use its fields.
func (h *handed) layoutOf(t types.Type, fields []form, pos token.Pos) *layout {
	s := structOf(t)
	again := false
	linear := false
	for i, f := range fields {
		again = again || f.kind != plainForm || f.layout != nil
		linear = linear || f.linear()
		field := s.Field(i)
		again = again || !field.Exported() && field.Pkg().Path() != h.root.Pkg().Path()
	}
	if !again {
		return nil
	}
	key := h.typeName(t) + "{"
	for _, f := range fields {
		key += f.key(h) + ";"
	}
	if l := h.layouts[key]; l != nil {
		return l
	}
	base := "struct"
	if named, ok := types.Unalias(t).(*types.Named); ok {
		base = named.Obj().Name()
	}
	l := &layout{key: key, name: h.name(base), t: t, fields: fields, linear: linear}
	h.layouts[key] = l
	var out strings.Builder
	fmt.Fprintf(&out, "type %s struct {\n", l.name)
	for i, f := range fields {
		if f.kind == knownForm {
			continue
		}
		name := s.Field(i).Name()
		if name == "_" {
			panic(handedError{pos, "struct with a blank field"})
		}
		fmt.Fprintf(&out, "\t%s %s\n", name, h.text(f))
	}
	out.WriteString("}\n")
	h.decls = append(h.decls, out.String())
	return l
}

// emptyLayout is the layout of a struct whose fields are all empty.
func (h *handed) emptyLayout(t types.Type, pos token.Pos) *layout {
	s := structOf(t)
	if s == nil {
		return nil
	}
	fields := make([]form, s.NumFields())
	for i := range fields {
		fields[i] = h.emptyForm(s.Field(i).Type(), s.Field(i), pos)
	}
	return h.layoutOf(t, fields, pos)
}

// emptyForm is the form of a field or a variable without a value.
func (h *handed) emptyForm(t types.Type, field *types.Var, pos token.Pos) form {
	if field != nil && h.lists[field] {
		return form{kind: listForm, t: t}
	}
	if structOf(t) != nil && h.usesFields(t) {
		if l := h.emptyLayout(t, pos); l != nil {
			return form{kind: structForm, t: t, layout: l}
		}
	}
	return plain(t)
}

// usesFields reports whether the new code may need the fields of t. A struct of
// another module that the code only passes on, such as time.Time, stays as it is.
func (h *handed) usesFields(t types.Type) bool {
	named, ok := types.Unalias(t).(*types.Named)
	return !ok || named.Obj().Pkg() == nil || h.follows(named.Obj().Pkg())
}

// zero writes the empty value of a form.
func (h *handed) zero(f form, pos token.Pos) string {
	switch {
	case f.kind == listForm:
		return fmt.Sprintf("make(%s, %d)", h.text(f), f.t.Underlying().(*types.Array).Len())
	case f.kind == structForm:
		var parts []string
		for i, field := range f.layout.fields {
			if field.kind == listForm || field.kind == structForm {
				parts = append(parts, structOf(f.t).Field(i).Name()+": "+h.zero(field, pos))
			} else if field.kind != plainForm {
				panic(handedError{pos, "empty struct with a reader"})
			}
		}
		return f.layout.name + "{" + strings.Join(parts, ", ") + "}"
	}
	switch u := f.t.Underlying().(type) {
	case *types.Struct, *types.Array:
		return h.typeName(f.t) + "{}"
	case *types.Basic:
		switch {
		case u.Info()&types.IsString != 0:
			return h.typeName(f.t) + `("")`
		case u.Info()&types.IsBoolean != 0:
			return h.typeName(f.t) + "(false)"
		case u.Info()&types.IsNumeric != 0:
			return h.typeName(f.t) + "(0)"
		}
	case *types.TypeParam:
		panic(handedError{pos, "type parameter"})
	}
	return "nil"
}

// follows reports whether the functions of a package get the new form.
func (h *handed) follows(p *types.Package) bool {
	if p == nil {
		return false
	}
	switch p.Path() {
	case "io", "bytes", "strings", "encoding/binary":
		return true
	}
	return sameModule(h.root.Pkg(), p)
}

// findLists looks for array fields that a function takes a slice of.
func (h *handed) findLists() {
	for f := range h.module {
		src, decl := h.table.declaration(f)
		ast.Inspect(decl.Body, func(n ast.Node) bool {
			if x, ok := n.(*ast.SliceExpr); ok {
				if sel, ok := ast.Unparen(x.X).(*ast.SelectorExpr); ok {
					if v, ok := src.info.Uses[sel.Sel].(*types.Var); ok && v.IsField() && isArrayType(v.Type()) {
						h.lists[v] = true
					}
				}
			}
			return true
		})
	}
}

func isArrayType(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Array)
	return ok
}

// changing returns the functions of the module that f reaches.
func (t *sourceTable) changing(f *types.Func) map[*types.Func]bool {
	out := map[*types.Func]bool{}
	var visit func(*types.Func)
	visit = func(f *types.Func) {
		if _, decl := t.declaration(f); decl == nil || out[f] || len(out) > maxReached {
			return
		}
		out[f] = true
		for _, g := range t.calls(f).calls {
			visit(g)
		}
	}
	visit(f)
	return out
}

// changesArguments reports whether f reaches a call that this form can help
// with: one that gets a slice or an interface which it may write to.
func (t *sourceTable) changesArguments(f *types.Func) bool {
	for g := range t.changing(f) {
		if t.handsOver(g) {
			return true
		}
	}
	return false
}

// handsOver looks at one function for changesArguments.
func (t *sourceTable) handsOver(f *types.Func) bool {
	if known, ok := t.hands[f]; ok {
		return known
	}
	src, decl := t.declaration(f)
	found := false
	params := map[types.Object]bool{}
	for v := range f.Signature().Params().Variables() {
		if _, ok := v.Type().Underlying().(*types.Slice); ok {
			params[v] = true
		}
	}
	// A field of a struct that belongs to the caller.
	changes := func(e ast.Expr) bool {
		for {
			sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
			if !ok {
				return false
			}
			if id, ok := ast.Unparen(sel.X).(*ast.Ident); ok {
				v, ok := src.info.Uses[id].(*types.Var)
				return ok && isPointerType(v.Type()) && (v == f.Signature().Recv() || slices.Contains(slices.Collect(f.Signature().Params().Variables()), v))
			}
			e = sel.X
		}
	}
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				found = found || changes(e)
				if at, ok := ast.Unparen(e).(*ast.IndexExpr); ok {
					if id, ok := ast.Unparen(at.X).(*ast.Ident); ok && params[src.info.Uses[id]] {
						found = true
					}
				}
			}
		case *ast.IncDecStmt:
			found = found || changes(x.X)
		case *ast.CallExpr:
			fun := ast.Unparen(x.Fun)
			if id, ok := fun.(*ast.Ident); ok {
				if b, ok := src.info.Uses[id].(*types.Builtin); ok && b.Name() == "copy" {
					found = true
				}
			}
			if g := staticFunction(src.info, fun); g != nil && g.Pkg() != nil {
				switch g.Pkg().Path() {
				case "io", "bytes", "encoding/binary":
					found = true
				case "strings":
					found = found || g.Name() == "NewReader"
				}
			}
		}
		return !found
	})
	if t.hands == nil {
		t.hands = map[*types.Func]bool{}
	}
	t.hands[f] = found
	return found
}
