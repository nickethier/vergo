package core

import (
	_ "embed"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Go's sort functions choose between several algorithms and recurse, so Vergo
// does not translate them. It trusts what they document, and reports that as an
// assumption: the result has the same elements, in the order of the comparison.
//
// A call such as sort.Slice(ys, less) changes the elements of ys. The copy of a
// function has the assignment ys = SortSlice(ys, less) in its place, where
// SortSlice is declared below. Its body says what it does to memory, for the
// checks that look at Go code. Lowering uses sortedList in place of the body.
// checkOwnedSlices then rejects every use of the elements from before the call,
// as after ys[0] = x.

//go:embed Sort.lean
var sortSupport string

//go:embed Compact.lean
var compactSupport string

const (
	sortedList = "sort"
	// Go code cannot import a path with a space.
	sortPackage = "vergo sort"
	sortTrust   = " calls a sort function of Go, which Vergo did not translate. It assumes that Go's sort functions keep the elements of a slice and put them in the order of the comparison. It assumes nothing about the order of elements that compare as equal, unless the function documents that it keeps their order. If the comparison is not a consistent order, it assumes only that the elements stay."
)

const sortSource = `package sort

func SlicesSort[S ~[]E, E any](x S) S {
	if len(x) != 0 {
		x[0] = x[0]
	}
	return x
}

func SliceReverse[S ~[]E, E any](x S) S {
	if len(x) != 0 {
		x[0] = x[0]
	}
	return x
}

func SliceCompact[S ~[]E, E comparable](x S) S {
	if len(x) != 0 {
		x[0] = x[0]
	}
	return x
}

func SlicesSortFloats[S ~[]E, E ~float32 | ~float64](x S) S {
	if len(x) != 0 && floatLess(x[0], x[0]) {
		x[0] = x[0]
	}
	return x
}

func floatLess[E ~float32 | ~float64](a, b E) bool {
	return a != a && b == b || a < b
}

func SlicesSortFunc[S ~[]E, E any](x S, cmp func(a, b E) int) S {
	if len(x) != 0 && cmp(x[0], x[0]) < 0 {
		x[0] = x[0]
	}
	return x
}

func SlicesSortStableFunc[S ~[]E, E any](x S, cmp func(a, b E) int) S {
	if len(x) != 0 && cmp(x[0], x[0]) < 0 {
		x[0] = x[0]
	}
	return x
}

func SortSlice[S ~[]E, E any](x S, less func(a, b E) bool) S {
	if len(x) != 0 && less(x[0], x[0]) {
		x[0] = x[0]
	}
	return x
}

func SortSliceStable[S ~[]E, E any](x S, less func(a, b E) bool) S {
	if len(x) != 0 && less(x[0], x[0]) {
		x[0] = x[0]
	}
	return x
}
`

// sorter is a sort function of Go.
type sorter struct {
	stand string // the function above that stands for it
	order string // what it promises, a definition in Sort.lean, or reversal or compaction
	// number tells the functions apart whose order of ties can differ.
	number int
	places bool // the comparison returns a bool, and takes indexes if it is an argument
}

// floatSort stands for slices.Sort, sort.Float64s and the like on floating-point
// numbers. Its comparison is the one that package cmp documents: a NaN comes
// before every number. So all NaNs are tied and so are 0 and -0, and Go does not
// say in which order they end up.
const floatSort = "slices.Sort for floating-point numbers"

// compares reports whether a function of the model says which of two elements
// comes first.
func (s sorter) compares() bool { return s.order == "unstable" || s.order == "stable" }

// Two functions that do not sort also change a slice in place. They have
// definitions of their own. Reports name the assumption about slices.Compact, see
// erasedSlices.
const (
	reversal   = "reverse"
	compaction = "compact"
)

var sorters = map[string]sorter{
	"slices.Reverse":        {stand: "SliceReverse", order: reversal},
	"slices.Compact":        {stand: "SliceCompact", order: compaction},
	"slices.Sort":           {stand: "SlicesSort", order: "sort"},
	"sort.Ints":             {stand: "SlicesSort", order: "sort"},
	"sort.Strings":          {stand: "SlicesSort", order: "sort"},
	"sort.Float64s":         {stand: "SlicesSort", order: "sort"},
	floatSort:               {stand: "SlicesSortFloats", order: "unstable", number: 5, places: true},
	"slices.SortFunc":       {stand: "SlicesSortFunc", order: "unstable", number: 1},
	"slices.SortStableFunc": {stand: "SlicesSortStableFunc", order: "stable", number: 2},
	"sort.Slice":            {stand: "SortSlice", order: "unstable", number: 3, places: true},
	"sort.SliceStable":      {stand: "SortSliceStable", order: "stable", number: 4, places: true},
}

// sortError says why Vergo cannot use what it knows about a sort function.
type sortError struct{ name, msg string }

func (e sortError) Error() string { return e.name + ": " + e.msg }

// sorterOf returns the name of the sort function that f is, or "".
func sorterOf(f *types.Func) string {
	if f == nil || f.Pkg() == nil || f.Signature().Recv() != nil {
		return ""
	}
	name := f.Pkg().Path() + "." + f.Name()
	if _, ok := sorters[name]; !ok {
		return ""
	}
	return name
}

func isFloatType(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsFloat != 0
}

// isFloatList reports whether t is a slice of floating-point numbers. Sorting it
// does not hide the order that it had before: 0 and -0 are tied, and different.
func isFloatList(t types.Type) bool {
	s, ok := t.Underlying().(*types.Slice)
	return ok && isFloatType(s.Elem())
}

// hasWordEquality reports whether t is a slice of strings, Booleans or integers,
// whose elements Vergo.compact can compare.
func hasWordEquality(t types.Type) bool {
	s, ok := t.Underlying().(*types.Slice)
	if !ok {
		return false
	}
	b, ok := s.Elem().Underlying().(*types.Basic)
	return ok && b.Info()&(types.IsString|types.IsBoolean|types.IsInteger) != 0
}

// sorterFor returns the name in sorters of the sort function called name for a
// slice with elements of the given type.
func sorterFor(name string, elem types.Type) string {
	if isFloatType(elem) && sorters[name].order == "sort" {
		return floatSort
	}
	return name
}

// standsFor returns the sort function that a copy from sortPackage stands for.
func standsFor(f *ssa.Function) string {
	if f == nil || f.Pkg == nil || f.Pkg.Pkg.Path() != sortPackage {
		return ""
	}
	stand, _, _ := strings.Cut(f.Name(), "_")
	for name, s := range sorters {
		if s.stand == stand && !strings.HasPrefix(name, "sort.") || s.stand == stand && s.order != "sort" {
			return name
		}
	}
	return ""
}

// sortFunctions returns the declarations in sortSource and mapSource.
func (t *sourceTable) sortFunctions(fset *token.FileSet) *types.Package {
	if t.sorts != nil {
		return t.sorts
	}
	var files []*ast.File
	for name, source := range map[string]string{"vergo-sort.go": sortSource, "vergo-maps.go": mapSource} {
		file, err := parser.ParseFile(fset, name, source, parser.SkipObjectResolution)
		if err != nil {
			panic(err)
		}
		files = append(files, file)
	}
	info := newInfo()
	var err error
	if t.sorts, err = (&types.Config{}).Check(sortPackage, fset, files, info); err != nil {
		panic(err)
	}
	t.packages[t.sorts] = &packageSource{info: info, syntax: files}
	return t.sorts
}

// sorted copies the statement s as an assignment of the sorted slice. It returns
// nil if s does not call a sort function.
func (u *copyUnit) sorted(s ast.Stmt) ast.Stmt {
	info := u.src.info
	statement, ok := s.(*ast.ExprStmt)
	if !ok || !u.c.generic {
		return nil
	}
	call, ok := ast.Unparen(statement.X).(*ast.CallExpr)
	if !ok {
		return nil
	}
	name := sorterOf(staticFunction(info, callee(call)))
	if name == "" || sorters[name].order == compaction {
		return nil // The argument of slices.Compact keeps its length, so it is not the result.
	}
	defer func() {
		if r := recover(); r != nil {
			if problem, ok := r.(copyError); ok {
				problem.feature = FeatureSlice
				panic(problem)
			}
			panic(r)
		}
	}()
	list := ast.Unparen(call.Args[0])
	var part *typedPart // a list with the elements of a part, see window_copies.go
	var before, after []ast.Stmt
	if _, cut := list.(*ast.SliceExpr); cut && u.c.more.lists && !sorters[name].places && u.ownComparison(call) {
		w, bounds := u.windowOf(list)
		if w == nil {
			return nil
		}
		first, own, last := u.ownPart(w)
		part, before, after = &own, append(bounds, first), last
	} else if !isPath(info, list) {
		u.fail(list.Pos(), name+" of a slice that is not a variable or a field")
	}
	t := u.typ(info.TypeOf(list), list.Pos())
	slice, ok := t.Underlying().(*types.Slice)
	if !ok {
		u.fail(list.Pos(), name+" of a value that is not a slice")
	}
	name = sorterFor(name, slice.Elem())
	from := sorters[name]
	stand := u.c.table.sortFunctions(u.c.fset).Scope().Lookup(from.stand).(*types.Func)
	value := &functionValue{code: u.c.declared(stand, []types.Type{t, slice.Elem()}, nil, call.Pos())}
	var less *functionValue
	if from.places && len(call.Args) == 2 {
		lit, ok := ast.Unparen(call.Args[1]).(*ast.FuncLit)
		if !ok {
			u.fail(call.Args[1].Pos(), "a comparison for "+name+" that is not written in the call")
		}
		less = u.comparison(lit, list, slice.Elem())
	} else if len(call.Args) == 2 {
		less = u.mustValue(call.Args[1], false)
	}
	var target ast.Expr
	if part != nil {
		target = part.make()
		old := u.ready
		u.ready = map[ast.Expr]ast.Expr{call.Args[0]: part.make()}
		defer func() { u.ready = old }()
	} else {
		target = u.expr(list)
	}
	fn, args := u.bindSort(value, call, less)
	result := &ast.CallExpr{Fun: fn, Lparen: call.Lparen, Args: args, Rparen: call.Rparen}
	u.c.info.Types[result] = types.TypeAndValue{Type: t}
	set := &ast.AssignStmt{Lhs: []ast.Expr{target}, TokPos: call.Pos(), Tok: token.ASSIGN, Rhs: []ast.Expr{result}}
	if part == nil {
		return set
	}
	return &ast.BlockStmt{Lbrace: call.Pos(), List: append(append(before, set), after...), Rbrace: call.End()}
}

// bindSort is bindCopy with a comparison that is already known.
func (u *copyUnit) bindSort(v *functionValue, call *ast.CallExpr, less *functionValue) (ast.Expr, []ast.Expr) {
	old := u.comparisons
	defer func() { u.comparisons = old }()
	u.comparisons = map[ast.Expr]*functionValue{}
	if less != nil {
		u.comparisons[call.Args[1]] = less
	}
	fn, args, _ := u.bindCopy(v, call)
	return fn, args
}

// isPath reports whether e is a variable or a field of one, which Go can read
// twice without a difference.
func isPath(info *types.Info, e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		_, ok := info.Uses[x].(*types.Var)
		return ok
	case *ast.SelectorExpr:
		sel := info.Selections[x]
		return sel != nil && sel.Kind() == types.FieldVal && isPath(info, x.X)
	}
	return false
}

func samePath(info *types.Info, a, b ast.Expr) bool {
	switch x := ast.Unparen(a).(type) {
	case *ast.Ident:
		y, ok := ast.Unparen(b).(*ast.Ident)
		return ok && info.Uses[x] != nil && info.Uses[x] == info.Uses[y]
	case *ast.SelectorExpr:
		y, ok := ast.Unparen(b).(*ast.SelectorExpr)
		return ok && info.Uses[x.Sel] == info.Uses[y.Sel] && samePath(info, x.X, y.X)
	}
	return false
}

// comparison returns less, which compares list[i] and list[j], as a function of
// two elements. It can use i and j only to read these elements.
func (u *copyUnit) comparison(less *ast.FuncLit, list ast.Expr, elem types.Type) *functionValue {
	info := u.src.info
	places := map[types.Object]bool{}
	for _, f := range less.Type.Params.List {
		for _, name := range f.Names {
			if o := info.Defs[name]; o != nil {
				places[o] = true
			}
		}
	}
	elements := map[*ast.IndexExpr]*ast.Ident{}
	ast.Inspect(less.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.IndexExpr:
			if id, ok := ast.Unparen(x.Index).(*ast.Ident); ok && places[info.Uses[id]] && samePath(info, x.X, list) {
				elements[x] = id
				return false
			}
		case *ast.Ident:
			if places[info.Uses[x]] {
				u.fail(x.Pos(), "a comparison that uses "+x.Name+" for something other than an element of the slice that it sorts")
			}
		}
		return true
	})
	// The comparison of the model gets copies of the elements.
	changed := func(e ast.Expr) {
		for {
			switch x := ast.Unparen(e).(type) {
			case *ast.SelectorExpr:
				e = x.X
				continue
			case *ast.IndexExpr:
				if elements[x] != nil {
					u.fail(x.Pos(), "a comparison that changes an element or takes its address")
				}
				e = x.X
				continue
			}
			return
		}
	}
	ast.Inspect(less.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				changed(e)
			}
		case *ast.IncDecStmt:
			changed(x.X)
		case *ast.RangeStmt:
			for _, e := range []ast.Expr{x.Key, x.Value} {
				if e != nil {
					changed(e)
				}
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				changed(x.X)
			}
		case *ast.SliceExpr:
			changed(x.X)
		case *ast.SelectorExpr:
			if sel := info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal && isPointerType(sel.Obj().(*types.Func).Signature().Recv().Type()) {
				changed(x.X)
			}
		}
		return true
	})
	old := u.elements
	defer func() { u.elements = old }()
	u.elements = elements
	v := u.literal(less, false)
	v.code.elements = elements
	pair := types.NewTuple(types.NewParam(less.Pos(), nil, "", elem), types.NewParam(less.Pos(), nil, "", elem))
	v.code.sig = types.NewSignatureType(nil, nil, nil, pair, v.code.sig.Results(), false)
	return v
}

// sortBody is the model of a function in sortPackage.
func (l *lowering) sortBody(name string) (*Program, error) {
	p, f := l.p, l.f
	p.Package, p.Function, _ = strings.Cut(name, ".")
	fail := func(msg string) (*Program, error) { return nil, sortError{name, msg} }
	if len(p.Inputs) == 0 || len(p.Results) != 1 || p.Inputs[0] != p.Results[0] || !isSequence(p.Inputs[0]) || len(p.Inputs) != len(f.Params) {
		return fail("a slice without a model")
	}
	e := &Expr{Op: sortedList, Type: p.Inputs[0], Value: name, Args: []*Expr{{Op: "arg", Type: p.Inputs[0]}}}
	if sorters[name].order == compaction {
		p.Erased |= erasedSlices
	}
	elem := sequenceElem(p.Inputs[0])
	if sorters[name].compares() {
		var less *ssa.Call
		for _, b := range f.Blocks {
			for _, inst := range b.Instrs {
				if c, ok := inst.(*ssa.Call); ok && c.Call.StaticCallee() != nil {
					less = c
				}
			}
		}
		if less == nil {
			return fail("a comparison that Vergo does not know")
		}
		id, err := l.bindCallee(callable{fn: less.Call.StaticCallee(), instance: less.Call.StaticCallee()}, false, false, nil, nil)
		if err != nil {
			return nil, err
		}
		e.ID = id
		elements := 0
		for i, a := range less.Call.Args {
			if j := slices.IndexFunc(f.Params, func(p *ssa.Parameter) bool { return p == a }); j >= 0 {
				if i >= len(p.Callees[id].Inputs) {
					return fail("a comparison without a model")
				}
				e.Args = append(e.Args, &Expr{Op: "arg", Type: p.Inputs[j], ID: j})
				continue
			}
			e.Args = append(e.Args, &Expr{Op: "param", Type: elem, ID: elements})
			elements++
		}
	}
	p.Entry = &Node{Kind: "return", Values: []*Expr{e}}
	if err := p.checkSort(e); err != nil {
		return fail(err.Error())
	}
	return p, nil
}

// checkSort checks a sort whose operands have the right types.
func (p *Program) checkSort(e *Expr) error {
	s, ok := sorters[e.Value]
	if !ok || !isSequence(e.Type) {
		return fmt.Errorf("unknown sort")
	}
	elem := sequenceElem(e.Type)
	if !s.compares() {
		if len(e.Args) != 1 || e.ID != 0 {
			return fmt.Errorf("unexpected comparison")
		}
		if s.order == reversal {
			return nil
		}
		if s.order == compaction {
			if elem != "string" && elem != "bool" && goInteger(elem, p.Bits).width == 0 {
				return fmt.Errorf("elements of type %s that the model cannot compare", elem)
			}
			return nil
		}
		if elem != "string" && goInteger(elem, p.Bits).width == 0 {
			return fmt.Errorf("elements of type %s have no order in the model", elem)
		}
		return nil
	}
	if e.ID < 0 || e.ID >= len(p.Callees) {
		return fmt.Errorf("missing comparison")
	}
	q := p.Callees[e.ID]
	if len(e.Args)-1 != len(q.Inputs) {
		return fmt.Errorf("comparison with other arguments")
	}
	result := "int"
	if s.places {
		result = "bool"
	}
	if len(q.Results) != 1 || q.Results[0] != result {
		return fmt.Errorf("comparison with another result")
	}
	elements := 0
	for i, a := range e.Args[1:] {
		switch {
		case a == nil:
			return fmt.Errorf("missing operand")
		case a.Op == "param" && a.ID == elements && a.Type == elem:
			elements++
		case a.Op == "arg" && a.ID > 0:
			// While Go sorts, the comparison must not see the memory of the slice.
			if p.holds(a.Type, func(t string) bool { return t == e.Type }) {
				return fmt.Errorf("a comparison that also uses another slice of the same type")
			}
		default:
			return fmt.Errorf("invalid operand %d of the comparison", i)
		}
	}
	if elements != 2 {
		return fmt.Errorf("comparison without two elements")
	}
	effects := summarizeEffects(q)
	if q.Step != nil || q.takesFuel() || q.Recursive || len(q.Blocks) != 0 {
		return fmt.Errorf("a comparison with a loop")
	}
	if effects.MayPanic {
		return fmt.Errorf("a comparison that can panic")
	}
	if effects.WritesMemory || q.Writable || q.WritableReceiver || q.ReadOnlyReceiver || q.HasStorage() || q.HasUnwind() || q.MapOrder || q.hasMemory() {
		return fmt.Errorf("a comparison that does more than compare")
	}
	return nil
}

// sorts reports whether p is the model of a sort function.
func (p *Program) sorts() bool {
	return p.Entry != nil && len(p.Entry.Values) == 1 && p.Entry.Values[0] != nil && p.Entry.Values[0].Op == sortedList
}

// Sorts reports whether p or a function that it calls uses a sort function of Go.
func (p *Program) Sorts() bool {
	return p.usesSort() || slices.ContainsFunc(p.Callees, (*Program).Sorts)
}

func (p *Program) usesSort() bool {
	return visitExpressions(p, func(e *Expr) bool { return e.Op == sortedList })
}

// trustsSort is false for slices.Reverse and slices.Compact, which have
// definitions of their own.
func (p *Program) trustsSort() bool {
	return visitExpressions(p, func(e *Expr) bool {
		return e.Op == sortedList && sorters[e.Value].order != reversal && sorters[e.Value].order != compaction
	})
}

// sortFunction writes the function that sorts, whose parameters are the slice
// and what the comparison keeps.
func (v *view) sortFunction(e *Expr, definition string) string {
	s := sorters[e.Value]
	elem := v.leanType(sequenceElem(e.Type))
	switch s.order {
	case reversal:
		return "(List.reverse : " + v.leanType(e.Type) + " → " + v.leanType(e.Type) + ")"
	case compaction:
		return "(Vergo.compact : " + v.leanType(e.Type) + " → " + v.leanType(e.Type) + ")"
	case "sort":
		return "(Vergo.Sort.sort (fun p0 p1 : " + elem + " => decide (p0 ≤ p1)))"
	}
	less := v.callABI(&Expr{Op: "call", ID: e.ID}).ns + "." + definition
	kept, binders := "", ""
	for i, a := range e.Args[1:] {
		if a.Op == "param" {
			less += fmt.Sprintf(" p%d", a.ID)
			continue
		}
		less += fmt.Sprintf(" k%d", i)
		kept += fmt.Sprintf(" (k%d : %s)", i, v.leanType(a.Type))
	}
	if !s.places {
		less = "decide (" + less + " < 0)"
	}
	sort := "Vergo.Sort." + s.order + " " + strconv.Itoa(s.number) + " (fun p0 p1 : " + elem + " => " + less + ")"
	if kept == "" {
		return par(sort)
	}
	binders = kept + " (xs : " + v.leanType(e.Type) + ")"
	return "(fun" + binders + " => " + sort + " xs)"
}

// sortOperands lists what sortFunction takes, in order.
func sortOperands(e *Expr) []*Expr {
	var out []*Expr
	for _, a := range e.Args[1:] {
		if a.Op != "param" {
			out = append(out, a)
		}
	}
	return append(out, e.Args[0])
}

func (v *view) sortTerm(e *Expr) string {
	s := v.sortFunction(e, "implementation")
	for _, a := range sortOperands(e) {
		s += " " + v.term(a)
	}
	return par(s)
}

func (v *view) quotedSort(e *Expr) string {
	args := sortOperands(e)
	fn := v.sortFunction(e, "interpreted")
	if len(args) == 1 {
		return par(".unary " + fn + " " + v.expression(args[0]))
	}
	r := par(".binary " + fn + " " + v.expression(args[0]) + " " + v.expression(args[1]))
	for _, a := range args[2:] {
		r = par(".binary (fun f x => f x) " + r + " " + v.expression(a))
	}
	return r
}

// sort is the evaluator's version of Sort.lean.
func (f *frame) sort(e *Expr) (Value, error) {
	list, err := f.expr(e.Args[0])
	if err != nil {
		return Value{}, err
	}
	s := sorters[e.Value]
	words := !isList(e.Type)
	items := slices.Clone(list.Fields)
	if words {
		for _, x := range list.Slice {
			items = append(items, Value{Word: x})
		}
	}
	switch s.order {
	case reversal:
		slices.Reverse(items)
		return sequenceOf(items, words), nil
	case compaction:
		items = slices.CompactFunc(items, func(a, b Value) bool { return a.Word == b.Word && slices.Equal(a.Slice, b.Slice) })
		return sequenceOf(items, words), nil
	}
	elem := sequenceElem(e.Type)
	before := func(a, b Value) (bool, error) { // whether a stays in front of b
		if s.order == "sort" {
			if elem == "string" {
				return slices.Compare(a.Slice, b.Slice) <= 0, nil
			}
			if goInteger(elem, f.p.Bits).signed {
				return int64(a.Word) <= int64(b.Word), nil
			}
			return a.Word <= b.Word, nil
		}
		old := f.params
		defer func() { f.params = old }()
		f.params = []Value{b, a}
		q := f.p.Callees[e.ID]
		less, err := f.call(f.p.operation(&Expr{Op: "call", Type: q.Results[0], ID: e.ID, Args: e.Args[1:]}))
		if !s.places {
			return int64(less.Word) >= 0, err
		}
		return less.Word == 0, err
	}
	var out []Value
	for _, x := range slices.Backward(items) {
		i := 0
		for ; i < len(out); i++ {
			first, err := before(x, out[i])
			if err != nil {
				return Value{}, err
			}
			if first {
				break
			}
		}
		out = slices.Insert(out, i, x)
	}
	return sequenceOf(out, words), nil
}

// sequenceOf puts items in a list, or in a slice of words.
func sequenceOf(items []Value, words bool) Value {
	if !words {
		return Value{Fields: items}
	}
	v := Value{}
	for _, x := range items {
		v.Slice = append(v.Slice, x.Word)
	}
	return v
}
