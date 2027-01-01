package core

import (
	"fmt"
	"go/token"
	"go/types"
	"iter"
	"maps"
	"reflect"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// An interface value is modeled as a record with a field Kind and one field for
// each type that the call graph looks for in the interface or puts into it.
// Kind is 0 for a nil interface and n for a value of the nth type, whose
// contents are then in that type's field. Any other Kind stands for a value of
// some other type. So a function can take an interface from an unknown caller:
// the model covers every value, and says nothing about one of another type.
//
// The fields of the other types mean nothing. Validate checks that no path reads
// a field unless it has found the Kind that goes with it. Vergo uses this model
// when it cannot describe the root in any other way.

const (
	InterfaceValuesAssumptionKey = "interface_values"
	InterfaceValuesAssumption    = "An interface is modeled as Kind and a field for each type that the code looks for in it or puts into it. Kind is 0 for nil and n for the nth of these types, whose field then holds the value. The other fields mean nothing. Any other Kind is a value of another type, which the model does not describe."
)

const unknownTypes = "method call on an interface that can hold values of unknown types"

const (
	variantKind  = 0   // the field Kind
	otherKind    = 255 // the Kind that the model gives to a value of an unlisted type
	maxVariants  = 200
	anyInterface = "record:any"
)

// VariantType is a type that an interface can hold. Field is the index of the
// record field with the value, or 0 if the type has no model.
type VariantType struct {
	Type  string
	Field int `json:",omitempty"`
}

// variantSet holds the interface types of one call graph and the types that each
// is known to hold. It is collected before lowering, so that every function in
// the graph uses the same records.
type variantSet struct {
	open   bool // Accept every interface, to check a signature alone.
	types  map[string][]types.Type
	sealed map[string]bool // interfaces that can hold no other type
	// For some of them this is an assumption.
	trusted map[string]bool
	foreign map[string]string // types of other packages that break it
	errors  *errorQuestions   // nil if an error is only a flag
	code    *codeIndex        // for what is known about types, or nil
	partly  bool              // An attempt met an interface that can hold types besides the listed ones.
	writes  bool              // A function sets a field behind a pointer that it got, or stores to a map.
	// apart holds types whose contents have no model in an interface, see
	// apartFromHolders. It is nil in the first attempt.
	apart map[string][]types.Type
}

// variantKey names the record of an interface type. It is empty for a type
// without one.
func variantKey(t types.Type) string { return (*codeIndex)(nil).variantKey(t) }

func (x *codeIndex) variantKey(t types.Type) string {
	t = types.Unalias(t)
	if isError(t) {
		return errorRecord
	}
	if !boxedInterfaceType(t) {
		return ""
	}
	if named, ok := t.(*types.Named); ok {
		if !packageType(named) {
			return ""
		}
		return x.recordKey(named)
	}
	if t.(*types.Interface).Empty() {
		return anyInterface
	}
	return ""
}

// listed returns the element type of a slice, and any other type as it is.
func listed(t types.Type) types.Type {
	if list, ok := t.Underlying().(*types.Slice); ok {
		return list.Elem()
	}
	return t
}

// mapInterfaces yields the interface types in the elements of map type t. Pointers
// are not followed.
func mapInterfaces(t types.Type) iter.Seq[types.Type] {
	return func(yield func(types.Type) bool) {
		seen := map[types.Type]bool{}
		var visit func(types.Type) bool
		visit = func(t types.Type) bool {
			if seen[t] {
				return true
			}
			seen[t] = true
			switch u := t.Underlying().(type) {
			case *types.Interface:
				return yield(t)
			case *types.Map:
				return visit(u.Elem())
			case *types.Slice:
				return visit(u.Elem())
			case *types.Struct:
				for f := range u.Fields() {
					if !visit(f.Type()) {
						return false
					}
				}
			}
			return true
		}
		visit(t)
	}
}

func (s *variantSet) covers(t types.Type) bool {
	_, ok := s.record(t)
	return ok
}

// record returns the name of the record of interface type t, if it has one here.
func (s *variantSet) record(t types.Type) (string, bool) {
	if s == nil {
		return "", false
	}
	key := s.code.variantKey(t)
	_, ok := s.types[key]
	return key, key != "" && (ok || s.open) && (key != errorRecord || s.errors != nil)
}

// index returns the Kind of a value of type held in interface t, or 0 if held is
// not one of the listed types.
func (s *variantSet) index(t, held types.Type) int {
	key := s.code.variantKey(t)
	i := slices.IndexFunc(s.types[key], func(x types.Type) bool { return types.Identical(x, held) })
	if i < 0 {
		return 0
	}
	return s.kindsBefore(key) + 1 + i
}

// variantWork bounds how many instructions the search for interfaces looks at.
const variantWork = 1 << 18

// interfaceStep is one thing that interfaceTypes learns from the body of a
// function. At most one of callee, invoked, question and key is set.
type interfaceStep struct {
	work     int             // instructions to count before the step
	callee   *ssa.Function   // a function to visit next
	invoked  *ssa.CallCommon // a call of an interface method
	question ssa.Instruction // an instruction that may ask about an error
	// The code uses the interface type iface, and held is a type that it holds or
	// nil.
	key         string
	iface, held types.Type
	error       bool // The function gets a value with an error in it.
	outside     bool // A call that may lead to unknown code returns one.
	writes      bool // The function stores to a map, or to memory that it did not make.
	// The code turns a value of this type into an error, which matters only if the
	// model has its message.
	boxed types.Type
}

// interfaceSteps lists what the body of f says about interfaces, in the order of
// the code. A scan asks for each function once for every root that calls it, so
// the steps are kept. Only the root keeps those of a copy that was made for it.
func (e *errorSources) interfaceSteps(f *ssa.Function) []interfaceStep {
	known := e.steps
	if e.sources.lasting(f.Pkg.Pkg) {
		known = e.sources.steps
	}
	steps, ok := known[f]
	if !ok {
		steps = findInterfaceSteps(f)
		known[f] = steps
	}
	return steps
}

func findInterfaceSteps(f *ssa.Function) (steps []interfaceStep) {
	buildPackage(f.Pkg)
	buildBody(f)
	work, errors, outside, writes := 0, false, false, false
	step := func(s interfaceStep) {
		s.work, work = work, 0
		steps = append(steps, s)
	}
	seen := map[types.Type]bool{}
	hold := func(t, held types.Type) {
		if held == nil && seen[t] {
			return
		}
		seen[t] = true
		key := variantKey(listed(t))
		if key == "" {
			return
		}
		if held != nil {
			if held = types.Unalias(held); types.IsInterface(held) {
				held = nil
			}
		}
		if !slices.ContainsFunc(steps, func(s interfaceStep) bool {
			return s.key == key && (held == nil || s.held != nil && types.Identical(s.held, held))
		}) {
			step(interfaceStep{key: key, iface: listed(t), held: held})
		}
	}
	add := func(t types.Type) {
		if isGoMap(t) && !seen[t] {
			seen[t] = true
			for u := range mapInterfaces(t) {
				hold(u, nil)
			}
		}
		hold(t, nil)
	}
	for _, p := range f.Params {
		add(p.Type())
		errors = errors || holdsError(p.Type(), map[types.Type]bool{})
	}
	for v := range f.Signature.Results().Variables() {
		add(v.Type())
	}
	for _, b := range f.Blocks {
		work += len(b.Instrs)
		for _, inst := range b.Instrs {
			if c, ok := inst.(*ssa.Call); ok && c.Call.StaticCallee() == nil {
				for r := range c.Call.Signature().Results().Variables() {
					outside = outside || holdsError(r.Type(), map[types.Type]bool{}) // It is an input too.
				}
			}
			if mayAsk(inst) {
				step(interfaceStep{question: inst})
			}
			switch v := inst.(type) {
			case *ssa.Store:
				writes = writes || !ownStorage(v.Addr)
			case *ssa.MapUpdate:
				writes = true
			case *ssa.Call:
				writes = writes || writtenMap(inst) != nil
			}
			switch v := inst.(type) {
			case *ssa.MakeInterface:
				if !isError(v.Type()) && !panicOnly(v) && !variadicPlumbing(v) {
					hold(v.Type(), v.X.Type())
				} else if isError(v.Type()) {
					step(interfaceStep{boxed: v.X.Type()})
				}
				continue
			case *ssa.TypeAssert:
				hold(v.X.Type(), v.AssertedType)
			case *ssa.Call:
				if v.Call.IsInvoke() {
					step(interfaceStep{invoked: &v.Call})
				} else if q := v.Call.StaticCallee(); q != nil {
					if q.Origin() != nil {
						q = q.Origin()
					}
					step(interfaceStep{callee: q})
				}
			}
			if v, ok := inst.(ssa.Value); ok {
				add(v.Type())
			}
		}
	}
	if work != 0 || errors || outside || writes {
		step(interfaceStep{error: errors, outside: outside, writes: writes})
	}
	return steps
}

// interfaceTypes finds the interfaces that f, and the functions that it calls,
// use as values. The result is nil if there are none. If trust is set, interfaces
// whose methods are called hold only types of their own package. If answers is
// set, errors are records too, and the result is nil if no code asks about one.
//
// trusts reports whether trust can make a difference, and asks whether answers can.
func (g *graph) interfaceTypes(f *ssa.Function, trust, answers bool) (set *variantSet, trusts, asks bool) {
	src := g.errors.sources
	s := &variantSet{types: map[string][]types.Type{}, sealed: map[string]bool{}, trusted: map[string]bool{}, foreign: map[string]string{}, code: g.code()}
	if answers {
		s.errors = &errorQuestions{texts: g.texts, identities: g.identities, root: f}
	}
	asked := g.texts || g.identities // Another model has failed because a function needs more information about an error.
	seen := map[*ssa.Function]bool{}
	work := variantWork
	interfaces := map[string]types.Type{}
	add := func(key string, t types.Type) bool {
		if key == errorRecord && !answers {
			return false
		}
		if _, ok := s.types[key]; !ok {
			s.types[key], interfaces[key] = nil, t
		}
		return true
	}
	hold := func(key string, t, held types.Type) {
		if add(key, t) && held != nil && len(s.types[key]) < maxVariants && !slices.ContainsFunc(s.types[key], func(x types.Type) bool { return types.Identical(x, held) }) {
			s.types[key] = append(s.types[key], held)
		}
	}
	var invoked []*ssa.CallCommon
	root := f
	var visit func(*ssa.Function)
	visit = func(f *ssa.Function) {
		if answers && len(seen) != 0 && f != nil && (f == root || f == root.Origin()) {
			s.errors.root, s.errors.made = nil, nil
		}
		if f == nil || f.Pkg == nil || seen[f] || work < 0 || f.Pkg.Pkg.Path() == "fmt" || answers && f.Pkg.Pkg.Path() == "errors" {
			return
		}
		seen[f] = true
		steps := g.errors.interfaceSteps(f)
		for i := range steps {
			step := &steps[i]
			work -= step.work
			switch {
			case step.callee != nil:
				visit(step.callee)
			case step.invoked != nil:
				invoked = append(invoked, step.invoked)
			case step.question != nil:
				if answers && s.errors.ask(g, step.question, func(t types.Type) { hold(errorRecord, types.Universe.Lookup("error").Type(), types.Unalias(t)) }) {
					asked = true
				}
			case step.boxed != nil:
				if answers && g.texts {
					hold(errorRecord, types.Universe.Lookup("error").Type(), types.Unalias(step.boxed))
				}
			case step.key != "":
				hold(step.key, step.iface, step.held)
			}
			s.writes = s.writes || step.writes
			asked = asked || step.error || step.outside && g.unknown != nil
			asks = asks || asked || step.question != nil
		}
	}
	complete := func(t types.Type, trust bool) {
		key := s.code.variantKey(t)
		found := src.sealedTypes(t, trust)
		if s.sealed[key] || !found.closed && !(trust && found.listed) {
			return
		}
		if found.foreign != "" {
			s.foreign[key] = found.foreign
			return
		}
		for _, held := range found.types {
			hold(key, t, types.Unalias(held))
		}
		s.sealed[key] = len(s.types[key]) == len(found.types)
		if s.sealed[key] && !found.closed {
			s.trusted[key] = true
		}
	}
	seal := func() {
		for _, key := range slices.Sorted(maps.Keys(interfaces)) {
			t := interfaces[key]
			delete(interfaces, key)
			complete(t, false)
		}
	}
	visit(f)
	seal()
	// The methods of the listed types belong to the graph too. Many calls are of
	// the same method, and only types that were found since are new to them.
	type invocation struct {
		key    string
		method *types.Func
	}
	followed := map[invocation]int{}
	for i := 0; i < len(invoked); i++ {
		c := invoked[i]
		key := s.code.variantKey(c.Value.Type())
		if trust {
			complete(c.Value.Type(), true)
		}
		j := followed[invocation{key, c.Method}]
		if j != 0 {
			seal()
		}
		for ; j < len(s.types[key]); j++ {
			visit(g.errors.variantMethod(f.Prog, s.types[key][j], c.Method))
			seal()
		}
		followed[invocation{key, c.Method}] = j
	}
	trusts = work < 0 || slices.ContainsFunc(invoked, func(c *ssa.CallCommon) bool {
		t := c.Value.Type()
		found := src.sealedTypes(t, false)
		return found.listed && !found.closed && !s.sealed[variantKey(t)]
	})
	asks = asks || work < 0
	if g.unknown != nil {
		// Nothing is known about these, so a call of their methods is unknown code.
		maps.DeleteFunc(s.types, func(key string, held []types.Type) bool {
			return len(held) == 0 && !s.sealed[key] && key != anyInterface && key != errorRecord
		})
	}
	if len(s.types) == 0 || work < 0 || answers && !asked {
		return nil, trusts, asks
	}
	if answers {
		if g.identities && !s.canTrackErrors(seen) {
			return nil, trusts, asks
		}
		held := s.types[errorRecord]
		chains := slices.DeleteFunc(slices.Clone(held), func(t types.Type) bool { return !g.wraps(t) })
		leaves := slices.DeleteFunc(slices.Clone(held), g.wraps)
		s.types[errorRecord], s.errors.leaves = slices.Concat(leaves, chains), len(leaves)
	}
	return s, trusts, asks
}

// variantMethod returns the declared method m of type t, or nil. If t is a
// pointer and the method is declared for what it points to, follow is true.
func variantMethod(prog *ssa.Program, t types.Type, m *types.Func) (f *ssa.Function, follow bool) {
	sel := types.NewMethodSet(t).Lookup(m.Pkg(), m.Name())
	if sel == nil {
		return nil, false
	}
	obj, ok := sel.Obj().(*types.Func)
	if !ok {
		return nil, false
	}
	recv := obj.Signature().Recv().Type()
	if len(sel.Index()) != 1 {
		// The method can belong to a struct in a field.
		held := t
		ptr, follow := t.(*types.Pointer)
		if follow {
			held = ptr.Elem()
		}
		if part := partType(held, sel.Index()[:len(sel.Index())-1]); part == nil || !types.Identical(recv, part) {
			return nil, false
		}
		return prog.FuncValue(obj), follow
	}
	if ptr, ok := t.(*types.Pointer); ok && types.Identical(recv, ptr.Elem()) {
		return prog.FuncValue(obj), true
	}
	if !types.Identical(recv, t) {
		return nil, false
	}
	return prog.FuncValue(obj), false
}

// partType returns the type of the field that path leads to from a struct of type
// t, or nil if there is a pointer or an interface on the way.
func partType(t types.Type, path []int) types.Type {
	for _, i := range path {
		s, ok := t.Underlying().(*types.Struct)
		if !ok {
			return nil
		}
		t = types.Unalias(s.Field(i).Type())
	}
	if types.IsInterface(t) {
		return nil
	}
	return t
}

// variantMethod is the function variantMethod for a search that asks again for
// each root of the program.
func (e *errorSources) variantMethod(prog *ssa.Program, t types.Type, m *types.Func) *ssa.Function {
	known := e.code.own.variants
	if named, ok := types.Unalias(derefType(t)).(*types.Named); ok && e.sources != nil && e.sources.packages[named.Obj().Pkg()] != nil && (m.Pkg() == nil || e.sources.packages[m.Pkg()] != nil) {
		known = e.code.shared.variants
	}
	key := variantCall{t, m}
	f, ok := known[key]
	if !ok {
		f, _ = variantMethod(prog, t, m)
		known[key] = f
	}
	return f
}

// variantRecord names the record of interface type t and builds it once.
func (l *lowering) variantRecord(t types.Type) string {
	if !l.variants.covers(t) {
		return ""
	}
	key := variantKey(t)
	if _, ok := l.p.Records[key]; ok {
		return key
	}
	if slices.Contains(l.outer, key) {
		return "" // One of the types holds the interface again.
	}
	l.outer = append(l.outer, key)
	defer func() { l.outer = l.outer[:len(l.outer)-1] }()
	r := Record{Name: "Any", Variant: true, Sealed: l.variants.sealed[key], Trusted: l.variants.trusted[key], Fields: []Field{{"Kind", "uint8"}}}
	if named, ok := types.Unalias(t).(*types.Named); ok {
		r.Name = named.Obj().Name()
	}
	if key == errorRecord {
		r.Name = "Error"
		for _, v := range l.variants.errors.vars {
			r.Types = append(r.Types, VariantType{Type: "var " + globalName(v)})
		}
	}
	used := map[string]bool{"Kind": true}
	for _, held := range l.variants.types[key] {
		alt := VariantType{Type: types.TypeString(held, (*types.Package).Path)}
		if typ := l.variantField(held); typ != "" && !l.variants.isApart(key, held) {
			name := variantName(held)
			base := name
			for n := 2; used[name]; n++ {
				name = fmt.Sprintf("%s_%d", base, n)
			}
			used[name] = true
			alt.Field = len(r.Fields)
			r.Fields = append(r.Fields, Field{name, typ})
		}
		r.Types = append(r.Types, alt)
	}
	if key == errorRecord {
		l.answerFields(&r, used)
	}
	if l.p.Records == nil {
		l.p.Records = make(map[string]Record)
	}
	l.p.Records[key] = r
	return key
}

// variantField returns the model of a value that an interface holds. A map can
// change after the interface has it.
func (l *lowering) variantField(held types.Type) string {
	if _, param := held.(*types.TypeParam); param {
		return ""
	}
	typ := l.argument(held)
	if isMap(typ) || typ == zoneType || typ == errorFlag {
		return ""
	}
	if !l.pointers && l.p.holds(typ, func(t string) bool { return !scalarType(t) && t != "string" }) {
		return "" // A write can change what the interface leads to.
	}
	return typ
}

// variantName names the field for a type: Text for Text, TextPointer for *Text
// and Int32List for []int32.
func variantName(t types.Type) string {
	name := "Value"
	switch u := types.Unalias(t).(type) {
	case *types.Named:
		name = u.Obj().Name()
	case *types.Basic:
		name = types.Typ[u.Kind()].Name()
	case *types.Pointer:
		return variantName(u.Elem()) + "Pointer"
	case *types.Slice:
		return variantName(u.Elem()) + "List"
	case *types.Array:
		return fmt.Sprintf("%sArray%d", variantName(u.Elem()), u.Len())
	}
	return strings.ToUpper(name[:1]) + name[1:]
}

func kindLiteral(kind int) *Expr {
	return &Expr{Op: "const", Type: "uint8", Value: strconv.Itoa(kind)}
}

// kindTest compares a Kind with a constant.
func kindTest(kind *Expr, n int) *Expr {
	if kind.Op == "const" {
		return boolLiteral(kind.Value == strconv.Itoa(n))
	}
	return &Expr{Op: "==", Type: "bool", Args: []*Expr{kind, kindLiteral(n)}}
}

// kindFact splits what kindTest makes into its parts.
func kindFact(e *Expr) (kind *Expr, n string, ok bool) {
	if e == nil || e.Op != "==" || len(e.Args) != 2 || e.Args[0] == nil || e.Args[1] == nil {
		return nil, "", false
	}
	kind, c := e.Args[0], e.Args[1]
	return kind, c.Value, (kind.Op == "field" && kind.ID == variantKind || isAnswer(kind) || codeKind(kind)) && kind.Type == "uint8" && c.Op == "const" && c.Type == "uint8"
}

// codeKind reports whether e is the Kind of an error that codeError has made.
func codeKind(e *Expr) bool {
	return e.Op == "lookup" && len(e.Args) == 4 && e.Args[1].Op == "const" && e.Args[2].Op == "const" && e.Args[3].Op == "const"
}

// knownKind reports whether a path knows if the Kind of an interface with
// record r is n, and the answer.
func (r Record) knownKind(facts []errorFact, kind *Expr, n int) (is, known bool) {
	want := strconv.Itoa(n)
	if kind.Op == "const" {
		return kind.Value == want, true
	}
	excluded := map[string]bool{}
	for _, f := range facts {
		k, value, ok := kindFact(f.flag)
		if !ok || !f.nonNil && value != want && !r.Sealed || !reflect.DeepEqual(k, kind) {
			continue
		}
		if f.nonNil || value == want {
			return f.nonNil && value == want, true
		}
		excluded[value] = true
	}
	if !r.Sealed || n > len(r.Types) {
		return false, false
	}
	for other := range 1 + len(r.Types) {
		if other != n && !excluded[strconv.Itoa(other)] {
			return false, false
		}
	}
	return true, true // Only n is left.
}

// variantOf returns the record of interface x to code that depends on whether its
// list of types is complete.
func (l *lowering) variantOf(x *Expr) Record {
	r := l.p.Records[x.Type]
	if !r.Sealed && l.variants != nil {
		l.variants.partly = true
	}
	return r
}

// trustMatters reports whether an attempt with set can differ from one with plain
// that failed. The two list the same types if trust only says that some lists are
// complete.
func (plain *variantSet) trustMatters(set *variantSet) bool {
	if plain == nil || plain.partly || (plain.errors == nil) != (set.errors == nil) {
		return true
	}
	if a, b := plain.errors, set.errors; a != nil && !(slices.Equal(a.vars, b.vars) && slices.Equal(a.is, b.is) && slices.Equal(a.as, b.as) && a.leaves == b.leaves && a.texts == b.texts) {
		return true
	}
	return !maps.EqualFunc(plain.types, set.types, slices.Equal)
}

// knownKind reports whether the path knows if interface x has Kind n.
func (l *lowering) knownKind(x *Expr, n int) (is, known bool) {
	return l.variantOf(x).knownKind(l.facts, l.field(x, variantKind), n)
}

// interfaceOf returns the model of v if it is an interface that has one.
func (l *lowering) interfaceOf(env bindings, v ssa.Value) *Expr {
	if !l.variants.covers(l.resolve(v.Type())) {
		return nil
	}
	return l.value(env, v)
}

// otherError converts an error to interface to, for example to pass it to a
// function that formats its arguments. It returns nil if the error could hold one
// of the types that the code looks for in to.
func (l *lowering) otherError(env bindings, v *ssa.ChangeInterface, to types.Type) *Expr {
	if !isError(v.X.Type()) || slices.ContainsFunc(l.variants.types[variantKey(to)], func(t types.Type) bool {
		return types.Implements(t, v.X.Type().Underlying().(*types.Interface))
	}) {
		return nil
	}
	x, typ := l.value(env, v.X), l.typ(to)
	if x == nil || typ == "" {
		return nil
	}
	e := l.zeroRecord(typ)
	if x.Type == errorRecord {
		e.Args[variantKind] = &Expr{Op: "lookup", Type: "uint8", Args: []*Expr{l.field(x, variantKind), kindLiteral(0), kindLiteral(0), kindLiteral(otherKind)}}
	} else if x.Type == errorFlag {
		e.Args[variantKind] = &Expr{Op: "lookup", Type: "uint8", Args: []*Expr{negate(&Expr{Op: "==", Type: "bool", Args: []*Expr{x, {Op: "const", Type: errorFlag, Value: "false"}}}), boolLiteral(false), kindLiteral(0), kindLiteral(otherKind)}}
	} else {
		return nil
	}
	return e
}

// variant makes the model of an interface that holds value x of type held.
func (l *lowering) variant(t, held types.Type, x *Expr) *Expr {
	typ := l.typ(t)
	r := l.p.Records[typ]
	kind := l.variants.index(t, held)
	if kind == 0 && l.unknown != nil && isDependency(t) {
		return nil // Its methods are not unknown code.
	}
	e := &Expr{Op: "struct", Type: typ}
	zeroes := map[string]*Expr{}
	for i, f := range r.Fields {
		switch {
		case i == variantKind && kind == 0:
			e.Args = append(e.Args, kindLiteral(otherKind))
		case i == variantKind:
			e.Args = append(e.Args, kindLiteral(kind))
		case kind != 0 && r.Types[kind-1].Field == i:
			if x == nil || x.Type != f.Type {
				return nil
			}
			e.Args = append(e.Args, x)
		default:
			e.Args = append(e.Args, l.zeroField(f.Type, zeroes))
		}
	}
	return e
}

// variantStep lowers the instructions that make an interface, look at its type
// or call its methods.
func (l *lowering) variantStep(b *ssa.BasicBlock, j int, env bindings, checks []*Expr, stores []ReceiverStore) (n *Node, handled bool, err error) {
	switch v := b.Instrs[j].(type) {
	case *ssa.MakeInterface:
		t := l.resolve(v.Type())
		if panicOnly(v) || !l.variants.covers(t) {
			return nil, false, nil
		}
		held := l.resolve(v.X.Type())
		x := l.value(env, v.X)
		if l.typ(t) == "" {
			return nil, true, l.fail(v, "interface without a model")
		}
		if env[v] = l.variant(t, held, x); env[v] == nil {
			return nil, true, l.fail(v, "interface made from a value that has no model")
		}
		return nil, true, nil
	case *ssa.ChangeInterface:
		from, to := l.resolve(v.X.Type()), l.resolve(v.Type())
		if panicOnly(v) || !l.variants.covers(to) {
			return nil, false, nil
		}
		x := l.interfaceOf(env, v.X)
		if x == nil {
			env[v] = l.otherError(env, v, to)
			return nil, env[v] != nil, nil
		}
		if nilKind, known := l.knownKind(x, 0); known && nilKind {
			env[v] = l.zeroRecord(l.typ(to))
			return nil, true, nil
		}
		kind, held := l.heldType(from, x)
		if kind == 0 {
			if env[v] = l.otherError(env, v, to); env[v] != nil {
				return nil, true, nil
			}
			return nil, true, l.fail(v, "conversion of an interface that can hold values of unknown types")
		}
		if env[v] = l.variant(to, held, l.held(x, kind)); env[v] == nil {
			return nil, true, l.fail(v, "conversion of an interface with a value that has no model")
		}
		return nil, true, nil
	case *ssa.BinOp:
		if v.Op != token.EQL && v.Op != token.NEQ || !l.variants.covers(l.resolve(v.X.Type())) {
			return nil, false, nil
		}
		x := v.X
		if isNil(x) {
			x = v.Y
		} else if !isNil(v.Y) {
			return nil, true, l.fail(v, "comparison of two interfaces, which can panic")
		}
		e := l.interfaceOf(env, x)
		if e == nil {
			return nil, false, nil
		}
		env[v] = kindTest(l.field(e, variantKind), 0)
		if is, known := l.knownKind(e, 0); known {
			env[v] = boolLiteral(is)
		}
		if v.Op == token.NEQ {
			env[v] = negate(env[v])
		}
		return nil, true, nil
	case *ssa.TypeAssert:
		n, err := l.variantAssert(b, j, v, env, checks, stores)
		return n, true, err
	case *ssa.Extract:
		a, ok := v.Tuple.(*ssa.TypeAssert)
		if !ok || env[v] != nil {
			return nil, ok, nil
		}
		if len(*v.Referrers()) != 0 {
			return nil, true, l.fail(a, "value of a type that has no model inside an interface").because(errInterfaceType)
		}
		return nil, true, nil
	case *ssa.Call:
		if !v.Call.IsInvoke() {
			return nil, false, nil
		}
		x := l.interfaceOf(env, v.Call.Value)
		if x == nil {
			return nil, false, nil
		}
		if is, known := l.knownKind(x, 0); known && is {
			n := &Node{Kind: "panic", Checks: checks, ReceiverStores: stores}
			l.p.locations.exits[n] = l.site(v)
			return n, true, nil
		} else if x.Type == errorRecord && v.Call.Method.Name() == "Error" && l.messageOnly(v) {
			n, err := l.messageStep(b, j, v, x, known, env, checks, stores)
			return n, true, err
		} else if x.Type == errorRecord && v.Call.Method.Name() == "Error" && l.errorTexts() {
			// textStep has split the path by Kind. The method of a listed type runs.
			if kind, _ := l.heldType(l.resolve(v.Call.Value.Type()), x); kind == 0 {
				env[v] = l.errorText(x, 'v')
				if env[v] == nil {
					return nil, true, l.errorFail(v, noMessage).because(errMessage)
				}
				return nil, true, nil
			}
		}
		if l.variantOf(x).Sealed {
			n, err := l.sealedStep(b, j, v, x, env, checks, stores)
			return n, n != nil || err != nil, err
		}
		if l.unknown != nil && isDependency(l.resolve(v.Call.Value.Type())) {
			n, err := l.otherKindStep(b, j, v, x, env, checks, stores)
			return n, n != nil || err != nil || env[v] != nil, err
		}
		if kind, _ := l.heldType(l.resolve(v.Call.Value.Type()), x); kind == 0 {
			if x.Type == errorRecord {
				return nil, true, l.fail(v, noMessage).because(errMessage)
			}
			if other := l.variants.foreign[variantKey(l.resolve(v.Call.Value.Type()))]; other != "" {
				return nil, true, l.fail(v, "method call on an interface that another package adds a type to, "+other)
			}
			return nil, true, l.fail(v, unknownTypes).because(errOpenInterface)
		}
	}
	return nil, false, nil
}

func negate(e *Expr) *Expr {
	if e.Op == "const" {
		return boolLiteral(e.Value == "false")
	}
	return &Expr{Op: "!", Type: "bool", Args: []*Expr{e}}
}

// heldType returns the listed type that the path knows to be in x, whose
// interface type is t, and its Kind. The Kind is 0 if the path does not know.
func (l *lowering) heldType(t types.Type, x *Expr) (int, types.Type) {
	key := variantKey(t)
	for i, held := range l.variants.types[key] {
		kind := l.variants.kindsBefore(key) + i + 1
		if is, known := l.knownKind(x, kind); known && is {
			return kind, held
		}
	}
	return 0, nil
}

// held returns the value in x for a Kind that the path knows, or nil if its type
// has no model.
func (l *lowering) held(x *Expr, kind int) *Expr {
	field := l.p.Records[x.Type].Types[kind-1].Field
	if field == 0 {
		return nil
	}
	return l.field(x, field)
}

// variantAssert lowers x.(T). Unless the path knows the type in x, it splits the
// path, so that each side knows whether the value is there.
func (l *lowering) variantAssert(b *ssa.BasicBlock, j int, v *ssa.TypeAssert, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	from, held := l.resolve(v.X.Type()), l.resolve(v.AssertedType)
	x := l.interfaceOf(env, v.X)
	if x == nil {
		return nil, l.fail(v, "type assertion on a value that has no model")
	}
	if types.IsInterface(held) {
		return nil, l.fail(v, "type assertion to an interface")
	}
	kind := l.variants.index(from, held)
	if kind == 0 {
		return nil, l.fail(v, "type assertion to a type that is not known in advance")
	}
	bind := func(env bindings, match bool) error {
		value := l.held(x, kind)
		if !match && value != nil {
			value = l.zeroField(value.Type, map[string]*Expr{})
		}
		if !v.CommaOk {
			if value == nil && len(*v.Referrers()) != 0 {
				return l.fail(v, "value of a type that has no model inside an interface").because(errInterfaceType)
			}
			env[v] = value
			return nil
		}
		for _, use := range *v.Referrers() {
			e, ok := use.(*ssa.Extract)
			if !ok {
				return l.fail(v, "expected assertion extracts")
			}
			if env[e] = value; e.Index == 1 {
				env[e] = boolLiteral(match)
			}
		}
		return nil
	}
	exit := func() *Node {
		n := &Node{Kind: "panic"}
		l.p.locations.exits[n] = l.site(v)
		return n
	}
	test := l.field(x, variantKind)
	if is, known := l.knownKind(x, kind); known {
		if !is && !v.CommaOk {
			n := exit()
			n.Checks, n.ReceiverStores = checks, stores
			return n, nil
		}
		return nil, bind(env, is)
	}
	if !l.work.charge(1+len(b.Instrs)-j, maxIRSize) {
		return nil, l.fail(v, "excessive path expansion").because(errLimit)
	}
	cond := kindTest(test, kind)
	return walkBranch(&Node{Checks: checks, ReceiverStores: stores}, cond, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
		if edge == 1 && !v.CommaOk {
			return exit(), nil
		}
		facts := l.facts
		defer func() { l.facts = facts }()
		l.facts = learnPointer(facts, cond, edge == 0)
		if err := bind(path, edge == 0); err != nil {
			return nil, err
		}
		return l.walkTail(b, j+1, path, nil, nil)
	})
}

// variantDispatch returns the method that a call through an interface runs, and
// its receiver. variantStep has checked that the path knows the type.
func (l *lowering) variantDispatch(env bindings, c *ssa.Call) (*ssa.Function, *Expr, error) {
	x := l.interfaceOf(env, c.Call.Value)
	kind, held := l.heldType(l.resolve(c.Call.Value.Type()), x)
	if kind == 0 {
		return nil, nil, l.fail(c, "unresolved interface receiver")
	}
	f, follow := variantMethod(l.f.Prog, held, c.Call.Method)
	if f == nil {
		return nil, nil, l.fail(c, "interface method that a type gets from a field")
	}
	receiver := l.held(x, kind)
	if receiver == nil {
		return nil, nil, l.fail(c, "method of a type that has no model inside an interface").because(errInterfaceType)
	}
	if follow {
		if !nonNil(l.facts, l.field(receiver, pointerFlag)) {
			return nil, nil, l.fail(c, "method of a pointer that can be nil inside an interface")
		}
		receiver = l.field(receiver, pointerValue)
	}
	path := types.NewMethodSet(held).Lookup(c.Call.Method.Pkg(), c.Call.Method.Name()).Index()
	path, ok := l.modelPath(receiver.Type, path[:len(path)-1])
	if !ok {
		return nil, nil, l.fail(c, "interface method that a type gets from a field that is not modeled").because(errUnmodeled)
	}
	for _, i := range path {
		receiver = l.field(receiver, i)
	}
	return f, receiver, nil
}

// interfaceFeature reports whether a function failed because of an interface.
func interfaceFeature(f *ssa.Function, err error) bool {
	for _, p := range f.Params {
		if variantKey(listed(p.Type())) != "" {
			return true
		}
	}
	op, ok := err.(*instructionError)
	return ok && (op.feature == FeatureInterface || op.feature == FeatureInterfaceCall)
}

// hasSealed reports whether the call graph of p has an interface whose types are
// all listed, by an assumption or without one.
func (p *Program) hasSealed(trusted bool) bool {
	for _, r := range p.Records {
		if r.Sealed && r.Trusted == trusted {
			return true
		}
	}
	return slices.ContainsFunc(p.Callees, func(q *Program) bool { return q.hasSealed(trusted) })
}

// hasVariants reports whether the call graph of p has interfaces as values.
func (p *Program) hasVariants() bool {
	for id, r := range p.Records {
		if r.Variant && id != errorRecord {
			return true
		}
	}
	return slices.ContainsFunc(p.Callees, (*Program).hasVariants)
}

// validateVariant checks the layout of the record of an interface.
func validateVariant(id string, r Record) error {
	next := 1
	seen := map[string]bool{}
	for _, t := range r.Types {
		if t.Type == "" || seen[t.Type] {
			return fmt.Errorf("invalid type %q in interface record %q", t.Type, id)
		}
		seen[t.Type] = true
		if t.Field != 0 {
			if t.Field != next {
				return fmt.Errorf("invalid field for %q in interface record %q", t.Type, id)
			}
			next++
		}
	}
	next, err := r.validateAnswers(id, next)
	if err != nil {
		return err
	}
	if r.Pointer || r.Trusted && !r.Sealed || len(r.Skipped) != 0 || len(r.Types) > maxVariants || len(r.Fields) != next || r.Fields[variantKind] != (Field{"Kind", "uint8"}) {
		return fmt.Errorf("invalid interface record %q", id)
	}
	return nil
}

// kindOf returns the Kind that goes with a field of an interface record.
func (r Record) kindOf(field int) int {
	return 1 + slices.IndexFunc(r.Types, func(t VariantType) bool { return t.Field == field })
}

// readsVariant checks that a path that reads field e of an interface has found
// the type that it belongs to.
func readsVariant(r Record, e *Expr, facts []errorFact) error {
	if e.ID == variantKind {
		return nil
	}
	x := e.Args[0]
	kind := &Expr{Op: "field", Type: "uint8", ID: variantKind, Args: []*Expr{x}}
	if x.Op == "struct" {
		kind = x.Args[variantKind]
	}
	if is, known := r.knownKind(facts, kind, r.kindOf(e.ID)); !known || !is {
		return fmt.Errorf("a value is taken from an interface that may hold another type")
	}
	return nil
}

// holdsInterface reports whether a value of type t can hold an interface, and
// with it a pointer. An error does not count, because its model has no contents.
func holdsInterface(t types.Type, seen map[types.Type]bool) bool {
	t = types.Unalias(t)
	if seen[t] || isError(t) {
		return false
	}
	seen[t] = true
	switch u := t.Underlying().(type) {
	case *types.Interface:
		return true
	case *types.Slice:
		return holdsInterface(u.Elem(), seen)
	case *types.Array:
		return holdsInterface(u.Elem(), seen)
	case *types.Pointer:
		return holdsInterface(u.Elem(), seen)
	case *types.Map:
		return holdsInterface(u.Elem(), seen)
	case *types.Struct:
		for f := range u.Fields() {
			if holdsInterface(f.Type(), seen) {
				return true
			}
		}
	}
	return false
}
