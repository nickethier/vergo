package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Go code clones a map before it changes it, copies one map into another and
// sorts the keys of a map:
//
//	out := maps.Clone(defaults)
//	maps.Copy(out, settings)
//	for _, k := range slices.Sorted(maps.Keys(out)) { ... }
//
// The functions of package maps use the runtime or return iterators. The copy of
// a function calls the functions below instead, which do the same. Their bodies
// are for the checks that look at Go code. Lowering uses the operations
// map-union, map-keys and map-values in their place.
//
// Go visits the keys in any order. A list of keys has the order of one loop over
// the map, so it counts as a loop, see visit. A sort of all keys, or of all
// elements, gives one result for every order, because equal numbers and strings
// cannot be told apart. The names that begin with Any are only for the argument
// of such a sort, so they are not a visit. The names that begin with Made are for
// a list that the code makes first, see placesKeys.
const mapSource = `package sort

func MapKeys[M ~map[K]V, K comparable, V any](m M) []K {
	var out []K
	for k := range m {
		out = append(out, k)
	}
	return out
}

func MapValues[M ~map[K]V, K comparable, V any](m M) []V {
	var out []V
	for _, v := range m {
		out = append(out, v)
	}
	return out
}

func AnyKeys[M ~map[K]V, K comparable, V any](m M) []K {
	var out []K
	for k := range m {
		out = append(out, k)
	}
	return out
}

func AnyValues[M ~map[K]V, K comparable, V any](m M) []V {
	var out []V
	for _, v := range m {
		out = append(out, v)
	}
	return out
}

func MadeKeys[M ~map[K]V, K comparable, V any](m M) []K {
	out := make([]K, 0)
	for k := range m {
		out = append(out, k)
	}
	return out
}

func MadeValues[M ~map[K]V, K comparable, V any](m M) []V {
	out := make([]V, 0)
	for _, v := range m {
		out = append(out, v)
	}
	return out
}

func SameMap[M ~map[K]V, K comparable, V any](m M) M { return m }

func SliceCopy[S ~[]E, E any](s S) []E { return append([]E(nil), s...) }

func MapCopy[M ~map[K]V, N ~map[K]V, K comparable, V any](to M, from N) {
	for k, v := range from {
		to[k] = v
	}
}

func MapFill[M ~map[K]V, N ~map[K]V, K comparable, V any](to M, from N) {
	for k, v := range from {
		to[k] = v
	}
}

func MapClone[M ~map[K]V, N ~map[K]V, K comparable, V any](to M, from N) {
	for k, v := range from {
		to[k] = v
	}
}
`

const (
	mapUnion  = "map-union"
	mapList   = "map-keys"
	mapValues = "map-values"

	copyKeys    = "MapKeys"
	copyValues  = "MapValues"
	sortKeys    = "AnyKeys"
	sortValues  = "AnyValues"
	madeKeys    = "MadeKeys" // like AnyKeys, but never nil
	madeValues  = "MadeValues"
	copyEntries = "MapCopy"
	sameEntries = "SameMap" // the result of maps.Clone, which nothing writes to
	// Both fill a map that the statement before made. The result of maps.Clone
	// is nil if its argument is, unless the code replaces it then.
	fillMade  = "MapFill"
	fillClone = "MapClone"

	nilClone  = "write to the result of maps.Clone, which is nil if its argument is. Go then panics, and the model cannot tell nil from an empty map. Add a check such as if out == nil { out = map[string]int{} }"
	otherCopy = "maps.Copy to a map that the function did not make"
	heldCopy  = "copy of a map that the function made, whose elements have slices"
)

// libraryNames says in messages what the source calls.
var libraryNames = strings.NewReplacer(
	sortPackage+"."+copyKeys, "maps.Keys", sortPackage+"."+sortKeys, "maps.Keys",
	sortPackage+"."+copyValues, "maps.Values", sortPackage+"."+sortValues, "maps.Values",
	sortPackage+"."+madeKeys, "range over a map", sortPackage+"."+madeValues, "range over a map",
	sortPackage+"."+sameEntries, "maps.Clone",
	"bytes."+readStand, "io.ReadAll", "strings."+readStand, "io.ReadAll",
	sortPackage+"."+copyEntries, "maps.Copy", sortPackage+"."+fillMade, "maps.Copy", sortPackage+"."+fillClone, "maps.Copy",
)

// mapHelper returns the name of the function of mapSource that c calls, or "".
func mapHelper(c *ssa.Call) string {
	f := c.Call.StaticCallee()
	if f == nil || f.Pkg == nil || f.Pkg.Pkg.Path() != sortPackage {
		return ""
	}
	name, _, _ := strings.Cut(f.Name(), "_")
	switch name {
	case copyKeys, copyValues, sortKeys, sortValues, madeKeys, madeValues, copyEntries, fillMade, fillClone:
		return name
	}
	return ""
}

// isCloneStand reports whether f stands for maps.Clone.
func isCloneStand(f *ssa.Function) bool {
	name, _, _ := strings.Cut(f.Name(), "_")
	return f.Pkg != nil && f.Pkg.Pkg.Path() == sortPackage && name == sameEntries
}

// writesMap reports whether inst puts the entries of another map in its first
// argument.
func writesMap(inst ssa.Instruction) string {
	if c, ok := inst.(*ssa.Call); ok {
		switch name := mapHelper(c); name {
		case copyEntries, fillMade, fillClone:
			return name
		}
	}
	return ""
}

// cloned returns the call that filled m with the entries of a map that can be
// nil, if m can be nil itself then.
func (l *lowering) cloned(m *ssa.MakeMap) *ssa.Call {
	for _, ref := range *m.Referrers() {
		if writesMap(ref) != fillClone {
			continue
		}
		c := ref.(*ssa.Call)
		if c.Call.Args[0] != m {
			continue
		}
		from := c.Call.Args[1]
		if made, ok := from.(*ssa.MakeMap); ok && l.cloned(made) == nil {
			continue
		}
		if v := l.choice(from); v != nil && v.key == nil && v.other.set {
			continue
		}
		return c
	}
	return nil
}

// copyMap lowers a call that puts the entries of one map in another one, which
// is env[m]. An entry of the first map of a union hides those of the second.
func (l *lowering) copyMap(env bindings, m *ssa.MakeMap, c *ssa.Call) error {
	name := mapHelper(c)
	if name == copyEntries && l.cloned(m) != nil {
		return l.fail(c, nilClone)
	}
	if name != copyEntries {
		l.p.Erased |= erasedMapClone
	}
	to, from := env[m], l.value(env, c.Call.Args[1])
	if to == nil || from == nil || to.Type != from.Type {
		return l.fail(c, "copy of a map without a model")
	}
	// An append to a slice in one of the maps could then reach the other one.
	if _, own := c.Call.Args[1].(*ssa.MakeMap); own && l.p.mapSlices(to.Type) {
		return l.fail(c, heldCopy)
	}
	if to.Op == "const" {
		env[m] = from
	} else if l.p.mapSlices(to.Type) {
		return l.fail(c, heldCopy)
	} else {
		env[m] = &Expr{Op: mapUnion, Type: to.Type, Args: []*Expr{from, to}}
	}
	return nil
}

// listMap lowers a call that returns the keys or the elements of a map.
func (l *lowering) listMap(env bindings, inst ssa.Instruction) (bool, error) {
	c, ok := inst.(*ssa.Call)
	if !ok {
		return false, nil
	}
	name, op := mapHelper(c), mapList
	switch name {
	case copyKeys, sortKeys, madeKeys:
	case copyValues, sortValues, madeValues:
		op = mapValues
	default:
		return false, nil
	}
	m, t := l.value(env, c.Call.Args[0]), l.argument(c.Type())
	if m == nil || !isMap(m.Type) || !isSequence(t) {
		return true, l.fail(c, "list from a map without a model")
	}
	if l.p.elementSlices(sequenceElem(t)) {
		return true, l.fail(c, "list of elements that have slices")
	}
	if name == copyKeys || name == copyValues {
		if err := l.visit(c, c.Call.Args[0]); err != nil {
			return true, err
		}
	}
	env[c] = &Expr{Op: op, Type: t, Args: []*Expr{m}}
	return true, nil
}

// libraryCall returns the package and the name of the function of package maps
// or slices that e calls.
func libraryCall(info *types.Info, e ast.Expr) (*ast.CallExpr, string) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil, ""
	}
	f := staticFunction(info, callee(c))
	if f == nil || f.Pkg() == nil || f.Signature().Recv() != nil {
		return nil, ""
	}
	if path := f.Pkg().Path(); path == "maps" || path == "slices" {
		return c, path + "." + f.Name()
	}
	return nil, ""
}

// helper returns a call of a function of mapSource or sortSource with arguments
// of the source. Every argument is a map or a slice.
func (u *copyUnit) helper(name string, at *ast.CallExpr, args ...ast.Expr) *ast.CallExpr {
	f := u.c.table.sortFunctions(u.c.fset).Scope().Lookup(name).(*types.Func)
	var targs []types.Type
	for _, a := range args {
		targs = append(targs, u.typ(u.src.info.TypeOf(a), a.Pos()))
	}
	switch t := targs[0].Underlying().(type) {
	case *types.Map:
		targs = append(targs, t.Key(), t.Elem())
	case *types.Slice:
		targs = append(targs, t.Elem())
	default:
		u.fail(at.Pos(), "a function of package maps or slices for a type parameter")
	}
	value := &functionValue{code: u.c.declared(f, targs, nil, at.Pos())}
	fn, out, sig := u.bindCopy(value, &ast.CallExpr{Fun: at.Fun, Lparen: at.Lparen, Args: args, Rparen: at.Rparen})
	call := &ast.CallExpr{Fun: fn, Lparen: at.Lparen, Args: out, Rparen: at.Rparen}
	switch sig.Results().Len() {
	case 0:
		u.c.info.Types[call] = types.TypeAndValue{Type: types.NewTuple()}
	default:
		u.c.info.Types[call] = types.TypeAndValue{Type: sig.Results().At(0).Type()}
	}
	return call
}

// collected copies slices.Collect(maps.Keys(m)) and the like as a list.
// If all is set, the caller sorts it by the order of the elements.
func (u *copyUnit) collected(seq ast.Expr, all bool) *ast.CallExpr {
	c, name := libraryCall(u.src.info, seq)
	names := map[string]string{"maps.Keys": copyKeys, "maps.Values": copyValues, "slices.Values": "SliceCopy"}
	if all {
		names["maps.Keys"], names["maps.Values"] = sortKeys, sortValues
	}
	if names[name] == "" || len(c.Args) != 1 {
		return nil
	}
	return u.helper(names[name], c, c.Args[0])
}

// mapExpr copies an expression that calls a function for maps or iterators, or
// returns nil.
func (u *copyUnit) mapExpr(x *ast.CallExpr) ast.Expr {
	if !u.c.generic {
		return nil
	}
	info := u.src.info
	c, name := libraryCall(info, x)
	switch name {
	case "maps.Clone":
		return u.helper(sameEntries, c, c.Args[0])
	case "slices.Compact":
		if !hasWordEquality(u.typ(info.TypeOf(c.Args[0]), c.Pos())) {
			return nil // The body of slice_sources.go compares the elements.
		}
		return u.helper(sorters[name].stand, c, c.Args[0])
	case "slices.Collect":
		if out := u.collected(c.Args[0], false); out != nil {
			return out
		}
	case "slices.Sorted":
		if list := u.collected(c.Args[0], !isFloatList(u.typ(info.TypeOf(c), c.Pos()))); list != nil {
			return u.sortList("slices.Sort", c, list, nil)
		}
	case "slices.SortedFunc", "slices.SortedStableFunc":
		if list := u.collected(c.Args[0], false); list != nil {
			sort := "slices.SortFunc"
			if name == "slices.SortedStableFunc" {
				sort = "slices.SortStableFunc"
			}
			return u.sortList(sort, c, list, c.Args[1])
		}
	}
	return nil
}

// sortList sorts list, which is already copied, by a function of the source.
func (u *copyUnit) sortList(name string, at, list *ast.CallExpr, less ast.Expr) ast.Expr {
	t := u.c.info.Types[list].Type
	name = sorterFor(name, t.Underlying().(*types.Slice).Elem())
	stand := u.c.table.sortFunctions(u.c.fset).Scope().Lookup(sorters[name].stand).(*types.Func)
	value := &functionValue{code: u.c.declared(stand, []types.Type{t, t.Underlying().(*types.Slice).Elem()}, nil, at.Pos())}
	call := &ast.CallExpr{Fun: at.Fun, Lparen: at.Lparen, Args: []ast.Expr{at.Args[0]}, Rparen: at.Rparen}
	var known *functionValue
	if less != nil {
		call.Args = append(call.Args, less)
		known = u.mustValue(less, false)
	}
	old := u.ready
	defer func() { u.ready = old }()
	u.ready = map[ast.Expr]ast.Expr{at.Args[0]: list}
	fn, args := u.bindSort(value, call, known)
	out := &ast.CallExpr{Fun: fn, Lparen: at.Lparen, Args: args, Rparen: at.Rparen}
	u.c.info.Types[out] = types.TypeAndValue{Type: t}
	return out
}

// mapRange writes a loop over the iterator of a map or a slice as a loop over
// the map or the slice, which is what the iterator does.
func (u *copyUnit) mapRange(x *ast.RangeStmt) *ast.RangeStmt {
	c, name := libraryCall(u.src.info, x.X)
	if !u.c.generic || c == nil || len(c.Args) != 1 {
		return nil
	}
	n := *x
	n.X = c.Args[0]
	switch name {
	case "maps.Keys", "maps.All", "slices.All":
	case "maps.Values", "slices.Values":
		if x.Key != nil {
			n.Key, n.Value = &ast.Ident{NamePos: x.Key.Pos(), Name: "_"}, x.Key
		}
	default:
		return nil
	}
	return &n
}

// mapStmts copies statements at the start of list that have to do with maps, or
// that copy a slice. It
// returns how many there are, or 0.
func (u *copyUnit) mapStmts(list []ast.Stmt) ([]ast.Stmt, int) {
	if !u.c.generic {
		return nil, 0
	}
	if out := u.copiesMap(list[0]); out != nil {
		return []ast.Stmt{out}, 1
	}
	if out := u.rewriteClone(list); out != nil {
		return out, 2
	}
	if out, n := u.clonesMap(list); n != 0 {
		return out, n
	}
	if out := u.sortsKeys(list); out != nil {
		return []ast.Stmt{out}, 1
	}
	if out := u.placesKeys(list); out != nil {
		return out, 3 // The sort comes next.
	}
	if out := u.beforeSorts(list); out != nil {
		return out, 1
	}
	return u.copiesList(list)
}

// copiesMap copies maps.Copy(to, from).
func (u *copyUnit) copiesMap(s ast.Stmt) ast.Stmt {
	x, ok := s.(*ast.ExprStmt)
	if !ok {
		return nil
	}
	c, name := libraryCall(u.src.info, x.X)
	if name != "maps.Copy" || len(c.Args) != 2 {
		return nil
	}
	return &ast.ExprStmt{X: u.helper(copyEntries, c, c.Args...)}
}

// clonesMap copies a statement that keeps a clone in a local variable, as
//
//	out := map[K]V{}
//	MapClone(out, m)
//
// With the statement if out == nil { out = map[K]V{} } after it, the clone
// cannot be nil.
func (u *copyUnit) clonesMap(list []ast.Stmt) ([]ast.Stmt, int) {
	info := u.src.info
	x, ok := list[0].(*ast.AssignStmt)
	if !ok || len(x.Lhs) != 1 || len(x.Rhs) != 1 || x.Tok != token.DEFINE && x.Tok != token.ASSIGN {
		return nil, 0
	}
	id, local := x.Lhs[0].(*ast.Ident)
	c, name := libraryCall(info, x.Rhs[0])
	if !local || id.Name == "_" || name != "maps.Clone" || !isPath(info, c.Args[0]) {
		return nil, 0
	}
	o, ok := info.ObjectOf(id).(*types.Var)
	if !ok || !u.around(o) || usesVariable(info, c.Args[0], o) || !types.Identical(o.Type(), info.TypeOf(c)) {
		return nil, 0
	}
	fill, used := fillClone, 1
	if len(list) > 1 && u.replacesNil(list[1], o) {
		fill, used = fillMade, 2
	}
	call := u.helper(fill, c, c.Args[0], c.Args[0])
	made := &ast.CompositeLit{Lbrace: c.Pos(), Rbrace: c.Pos()}
	u.c.info.Types[made] = types.TypeAndValue{Type: u.typ(o.Type(), c.Pos())}
	if u.states[o].state != nil {
		// The variable is a field here, see shared_state.go. A new variable takes the clone.
		v := types.NewVar(id.Pos(), u.pkg.pkg, id.Name, u.typ(o.Type(), id.Pos()))
		first := &ast.AssignStmt{Lhs: []ast.Expr{u.c.definition(v)}, TokPos: x.TokPos, Tok: token.DEFINE, Rhs: []ast.Expr{made}}
		call.Args[0] = u.c.use(v, id.Pos())
		return []ast.Stmt{first, &ast.ExprStmt{X: call}, u.store(o, u.c.use(v, id.Pos()), id.Pos())}, used
	}
	first := &ast.AssignStmt{Lhs: []ast.Expr{u.expr(id)}, TokPos: x.TokPos, Tok: x.Tok, Rhs: []ast.Expr{made}}
	call.Args[0] = u.c.use(u.variable(o), id.Pos())
	return []ast.Stmt{first, &ast.ExprStmt{X: call}}, used
}

func usesVariable(info *types.Info, e ast.Expr, o types.Object) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		found = found || ok && info.Uses[id] == o
		return !found
	})
	return found
}

// replacesNil recognizes if out == nil { out = map[K]V{} }, also with make.
func (u *copyUnit) replacesNil(s ast.Stmt, o types.Object) bool {
	info := u.src.info
	x, ok := s.(*ast.IfStmt)
	if !ok || x.Init != nil || x.Else != nil || len(x.Body.List) != 1 {
		return false
	}
	names := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && info.Uses[id] == o
	}
	cond, ok := ast.Unparen(x.Cond).(*ast.BinaryExpr)
	if !ok || cond.Op != token.EQL || !names(cond.X) || !info.Types[cond.Y].IsNil() {
		return false
	}
	set, ok := x.Body.List[0].(*ast.AssignStmt)
	if !ok || set.Tok != token.ASSIGN || len(set.Lhs) != 1 || len(set.Rhs) != 1 || !names(set.Lhs[0]) {
		return false
	}
	switch e := ast.Unparen(set.Rhs[0]).(type) {
	case *ast.CompositeLit:
		return len(e.Elts) == 0
	case *ast.CallExpr:
		// A size is only a hint, but evaluating it could have an effect.
		return builtinName(info, e) == "make" && !slices.ContainsFunc(e.Args[1:], func(a ast.Expr) bool { return !plainSize(info, a) })
	}
	return false
}

// plainSize reports whether e is a constant, a variable, a length or a sum of
// these.
func plainSize(info *types.Info, e ast.Expr) bool {
	e = ast.Unparen(e)
	if info.Types[e].Value != nil || isPath(info, e) && isIdent(e) {
		return true
	}
	switch x := e.(type) {
	case *ast.CallExpr:
		return builtinName(info, x) == "len" && isIdent(x.Args[0])
	case *ast.BinaryExpr:
		return x.Op == token.ADD && plainSize(info, x.X) && plainSize(info, x.Y)
	}
	return false
}

func isIdent(e ast.Expr) bool {
	_, ok := ast.Unparen(e).(*ast.Ident)
	return ok
}

// sortsKeys copies the loop in
//
//	for k := range m {
//		keys = append(keys, k)
//	}
//	sort.Strings(keys)
//
// as keys = append(keys, AnyKeys(m)...). The sort comes next, so the order of the
// loop makes no difference. The same goes for a loop over the elements.
func (u *copyUnit) sortsKeys(list []ast.Stmt) ast.Stmt {
	info := u.src.info
	x, ok := list[0].(*ast.RangeStmt)
	if !ok || len(list) < 2 || x.Tok != token.DEFINE || len(x.Body.List) != 1 {
		return nil
	}
	t := info.TypeOf(x.X)
	if t == nil || !isMapType(u.typ(t, x.X.Pos())) {
		return nil
	}
	blank := func(e ast.Expr) bool {
		id, ok := e.(*ast.Ident)
		return e == nil || ok && id.Name == "_"
	}
	name, kept := sortKeys, x.Key
	if blank(x.Key) {
		name, kept = sortValues, x.Value
	} else if !blank(x.Value) {
		return nil
	}
	if blank(kept) {
		return nil
	}
	set, ok := x.Body.List[0].(*ast.AssignStmt)
	if !ok || set.Tok != token.ASSIGN || len(set.Lhs) != 1 || len(set.Rhs) != 1 || !isIdent(set.Lhs[0]) {
		return nil
	}
	add, ok := ast.Unparen(set.Rhs[0]).(*ast.CallExpr)
	if !ok || builtinName(info, add) != "append" || len(add.Args) != 2 || add.Ellipsis.IsValid() || !samePath(info, add.Args[0], set.Lhs[0]) {
		return nil
	}
	o, ok := info.Uses[ast.Unparen(set.Lhs[0]).(*ast.Ident)].(*types.Var)
	added, plain := ast.Unparen(add.Args[1]).(*ast.Ident)
	if !ok || !plain || info.Uses[added] == nil || info.Uses[added] != info.Defs[kept.(*ast.Ident)] || !u.around(o) || usesVariable(info, x.X, o) {
		return nil
	}
	next, ok := list[1].(*ast.ExprStmt)
	if !ok {
		return nil
	}
	sort, ok := ast.Unparen(next.X).(*ast.CallExpr)
	if !ok || sorters[sorterOf(staticFunction(info, callee(sort)))].order != "sort" || !samePath(info, sort.Args[0], set.Lhs[0]) || isFloatList(u.typ(o.Type(), x.Pos())) {
		return nil
	}
	out := &ast.CallExpr{Fun: u.expr(add.Fun), Lparen: add.Lparen, Args: []ast.Expr{u.expr(add.Args[0]), u.helper(name, add, x.X)}, Ellipsis: add.Args[1].Pos(), Rparen: add.Rparen}
	u.retype(add, out)
	return &ast.AssignStmt{Lhs: []ast.Expr{u.expr(set.Lhs[0])}, TokPos: set.TokPos, Tok: token.ASSIGN, Rhs: []ast.Expr{out}}
}

func isMapType(t types.Type) bool {
	_, ok := t.Underlying().(*types.Map)
	return ok
}
