package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// elementWriter explains how pkg could write an element of the slice that the
// declaration of v built, once the slice has left v, as in
//
//	var none = []byte{0}
//
//	func end() []byte { return none }
//
// The elements have a basic type. It returns "" if no function of pkg does. It
// follows the slice through the functions of pkg. In memory, it only tells apart
// fields with different names, so that a conversion between structs does not
// matter. No other package gets the slice as an argument, unless the function is
// known to only read it.
//
// Another package can get the slice as a result or in a struct. That is like an
// exported variable: Vergo looks for direct writes, and assumes that no other
// package writes it in another way.
func (g *graph) elementWriter(v *ssa.Global) string {
	w := &lentSlice{
		variable: v, elem: derefType(v.Type()).Underlying().(*types.Slice).Elem(),
		values: map[ssa.Value]bool{}, fields: map[string]bool{}, stored: map[types.Object]bool{}, results: map[lentResult]bool{},
	}
	if g.errors.sources != nil {
		w.arguments(g.errors.sources.packages[v.Pkg.Pkg])
	} else {
		w.arguments(nil)
	}
	start := v.Pkg.Func("init")
	var functions []*ssa.Function
	for _, f := range packageFunctions(v.Pkg) {
		if f.Pkg != nil && f.Pkg != v.Pkg {
			continue // A method of a type that the package gives another name.
		}
		if f.Syntax() != nil && f.Synthetic == "" && len(f.Blocks) == 0 && f != start {
			return changer(f, start) + " can change it" // The SSA builder failed, or the body is in assembly.
		}
		functions = append(functions, f)
	}
	for w.changed = true; w.changed; {
		w.changed = false
		for _, f := range functions {
			for _, v := range f.FreeVars {
				if w.memory && w.slice(v.Type()) {
					mark(w, w.values, ssa.Value(v))
				}
			}
			for inst := range instructions(f) {
				w.follow(inst)
			}
		}
	}
	for _, f := range functions {
		for inst := range instructions(f) {
			if w.writes(inst) {
				return changer(f, start) + " can change it"
			}
		}
	}
	for r := range w.results {
		if o := r.f.Object(); o != nil {
			if by := g.errors.sources.changedName(elementsName(o)); by != "" {
				return "package " + by + " can change it"
			}
		}
	}
	for f := range w.stored {
		if by := g.errors.sources.changedName(elementsName(f)); by != "" {
			return "package " + by + " can change it"
		}
	}
	return ""
}

type lentResult struct {
	f     *ssa.Function
	index int
}

// lentSlice says where the slice of a variable can be.
type lentSlice struct {
	variable *ssa.Global
	elem     types.Type
	values   map[ssa.Value]bool
	fields   map[string]bool       // by name
	stored   map[types.Object]bool // The fields that the package stores it in.
	memory   bool                  // Anywhere else in memory, such as in a list or a captured variable.
	results  map[lentResult]bool
	changed  bool

	whole, parts bool // A type parameter can stand for the slice, or for its elements.
}

// arguments looks at the types that the package gives for type parameters.
func (w *lentSlice) arguments(src *packageSource) {
	w.whole, w.parts = src == nil, src == nil
	if src == nil {
		return
	}
	for _, instance := range src.info.Instances {
		for t := range instance.TypeArgs.Types() {
			if s, ok := t.Underlying().(*types.Slice); ok {
				_, parameter := types.Unalias(s.Elem()).(*types.TypeParam)
				w.whole = w.whole || parameter || types.Identical(s.Elem(), w.elem)
			}
			w.parts = w.parts || types.Identical(t, w.elem)
		}
	}
}

func mark[K comparable](w *lentSlice, m map[K]bool, k K) {
	if !m[k] {
		m[k], w.changed = true, true
	}
}

func (w *lentSlice) markMemory() { w.changed, w.memory = w.changed || !w.memory, true }

// anywhere reports whether code that Vergo does not follow could return the slice.
func (w *lentSlice) anywhere() bool { return w.memory || len(w.fields)+len(w.results) != 0 }

// slice reports whether t is a slice of such elements. In a generic function, a
// type parameter can stand for the elements or for the whole slice.
func (w *lentSlice) slice(t types.Type) bool {
	if _, ok := types.Unalias(t).(*types.TypeParam); ok {
		return w.whole
	}
	s, ok := t.Underlying().(*types.Slice)
	if !ok {
		return false
	}
	_, parameter := types.Unalias(s.Elem()).(*types.TypeParam)
	return parameter && w.parts || types.Identical(s.Elem(), w.elem)
}

func fieldAt(t types.Type, i int) *types.Var {
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	return t.Underlying().(*types.Struct).Field(i)
}

// holds reports whether the memory at addr can hold the slice.
func (w *lentSlice) holds(addr ssa.Value) bool {
	switch x := addr.(type) {
	case *ssa.Global:
		return x == w.variable || w.memory
	case *ssa.FieldAddr:
		return w.fields[fieldAt(x.X.Type(), x.Field).Name()]
	}
	return w.memory
}

// put notes that the slice is in the memory at addr.
func (w *lentSlice) put(addr ssa.Value) {
	if x, ok := addr.(*ssa.FieldAddr); ok {
		f := fieldAt(x.X.Type(), x.Field)
		mark(w, w.fields, f.Name())
		w.stored[f] = true
	} else {
		w.markMemory()
	}
}

func (w *lentSlice) follow(inst ssa.Instruction) {
	switch x := inst.(type) {
	case *ssa.Store:
		if w.values[x.Val] {
			w.put(x.Addr)
		}
		return
	case *ssa.Return:
		for i, v := range x.Results {
			if w.values[v] {
				mark(w, w.results, lentResult{declaredIn(x.Parent()), i})
			}
		}
		return
	case *ssa.FieldAddr:
		// With the address of a field, the slice moves between the field and
		// other memory.
		if !w.slice(derefType(x.Type())) {
			return
		}
		name := fieldAt(x.X.Type(), x.Field).Name()
		if w.fields[name] == w.memory {
			return
		}
		for _, ref := range *x.Referrers() {
			switch ref := ref.(type) {
			case *ssa.DebugRef, *ssa.UnOp:
				continue
			case *ssa.Store:
				if ref.Val != x {
					continue
				}
			}
			mark(w, w.fields, name)
			w.markMemory()
		}
		return
	case *ssa.MapUpdate:
		if w.values[x.Key] || w.values[x.Value] {
			w.markMemory()
		}
		return
	case *ssa.Send:
		if w.values[x.X] {
			w.markMemory()
		}
		return
	case *ssa.Select:
		for _, s := range x.States {
			if s.Send != nil && w.values[s.Send] {
				w.markMemory()
			}
		}
		return
	case *ssa.MakeClosure:
		for _, v := range x.Bindings {
			if w.values[v] {
				w.markMemory()
			}
		}
		return
	}
	if c, ok := inst.(ssa.CallInstruction); ok {
		if f := w.own(c.Common()); f != nil {
			for i, a := range c.Common().Args {
				if w.values[a] && i < len(f.Params) {
					mark(w, w.values, ssa.Value(f.Params[i]))
				}
			}
		}
	}
	if v, ok := inst.(ssa.Value); ok && !w.values[v] && w.slice(v.Type()) && w.from(v) {
		mark(w, w.values, v)
	}
}

func declaredIn(f *ssa.Function) *ssa.Function {
	if o := f.Origin(); o != nil {
		return o
	}
	return f
}

// own returns the function of the package that c calls, or nil.
func (w *lentSlice) own(c *ssa.CallCommon) *ssa.Function {
	if f := c.StaticCallee(); f != nil && declaredIn(f).Pkg == w.variable.Pkg {
		return declaredIn(f)
	}
	return nil
}

// from reports whether v, which has the type of the slice, can be the slice or
// a part of it.
func (w *lentSlice) from(v ssa.Value) bool {
	switch x := v.(type) {
	case *ssa.MakeSlice:
		return false
	case *ssa.Convert:
		return w.values[x.X] // Otherwise it is a copy of a string.
	case *ssa.UnOp:
		if x.Op == token.MUL {
			return w.holds(x.X)
		}
		return w.memory
	case *ssa.Slice:
		return w.values[x.X]
	case *ssa.ChangeType:
		return w.values[x.X]
	case *ssa.Field:
		return w.fields[fieldAt(x.X.Type(), x.Field).Name()]
	case *ssa.Phi:
		for _, e := range x.Edges {
			if w.values[e] {
				return true
			}
		}
		return false
	case *ssa.Call:
		return w.returned(x, 0)
	case *ssa.Extract:
		if c, ok := x.Tuple.(*ssa.Call); ok {
			return w.returned(c, x.Index)
		}
	}
	return w.memory // From a map, a channel, an interface or an array.
}

// returned reports whether result i of a call can be the slice. Code of a test
// often gets bytes from another package, such as an encoder, and hands them to
// one that compares them. It can also get this slice that way, but does not count
// for it: no program runs a test.
func (w *lentSlice) returned(call *ssa.Call, i int) bool {
	c := &call.Call
	if b, ok := c.Value.(*ssa.Builtin); ok {
		return b.Name() == "append" && w.values[c.Args[0]]
	}
	if f := w.own(c); f != nil {
		return w.results[lentResult{f, i}]
	}
	return w.anywhere() && !inTest(call.Parent()) && !w.makesResult(c)
}

// makesResult reports whether c calls code that cannot have the slice: a function
// of the standard library that gets only numbers, texts and lists of them. A list
// that can be the slice counts as written, see writes.
func (w *lentSlice) makesResult(c *ssa.CallCommon) bool {
	plain := func(t types.Type) bool {
		if s, ok := t.Underlying().(*types.Slice); ok {
			t = s.Elem()
		}
		_, ok := t.Underlying().(*types.Basic)
		return ok
	}
	if slices.ContainsFunc(c.Args, func(a ssa.Value) bool { return !plain(a.Type()) }) {
		return false
	}
	if c.IsInvoke() { // By its contract, it appends to the argument.
		return c.Method.FullName() == "(hash.Hash).Sum"
	}
	f := c.StaticCallee()
	if f == nil || f.Signature.Recv() != nil || f.Pkg == nil {
		return false
	}
	first, _, _ := strings.Cut(f.Pkg.Pkg.Path(), "/")
	return slices.Contains([]string{"bytes", "crypto", "encoding", "hash", "os", "strconv", "strings", "unicode"}, first)
}

func inTest(f *ssa.Function) bool {
	return f.Prog != nil && strings.HasSuffix(f.Prog.Fset.Position(f.Pos()).Filename, "_test.go")
}

// writes reports whether inst can write an element, or hands the slice to code
// that Vergo does not follow.
func (w *lentSlice) writes(inst ssa.Instruction) bool {
	switch x := inst.(type) {
	case *ssa.IndexAddr:
		if !w.values[x.X] {
			return false
		}
		for _, ref := range *x.Referrers() {
			switch ref := ref.(type) {
			case *ssa.DebugRef:
			case *ssa.UnOp:
				if ref.Op != token.MUL {
					return true
				}
			default:
				return true
			}
		}
		return false
	case *ssa.MakeInterface:
		return w.values[x.X]
	case *ssa.SliceToArrayPointer:
		return w.values[x.X]
	case *ssa.MultiConvert:
		return w.values[x.X]
	case *ssa.Convert:
		// A copy for a string is fine, a pointer of package unsafe is not.
		b, ok := x.Type().Underlying().(*types.Basic)
		return w.values[x.X] && !(ok && b.Info()&types.IsString != 0)
	}
	call, ok := inst.(ssa.CallInstruction)
	if !ok {
		return false
	}
	c := call.Common()
	if b, ok := c.Value.(*ssa.Builtin); ok {
		switch b.Name() {
		case "len", "cap":
			return false
		case "append", "copy":
			// The elements from the other argument are copied. Append can write past
			// the end of a slice that was cut before.
			return w.values[c.Args[0]]
		}
	} else if w.own(c) != nil {
		return false // The body of the function is checked too.
	}
	for _, a := range c.Args {
		if w.values[a] && !readsElements(c) {
			return true
		}
	}
	return false
}

// readsElements reports whether c calls a function of another package that only
// reads the slices that it gets and returns no part of them.
func readsElements(c *ssa.CallCommon) bool {
	name, sig := "", c.Signature()
	if c.IsInvoke() {
		name = c.Method.Name()
	} else if f := c.StaticCallee(); f == nil {
		return false
	} else if f = declaredIn(f); f.Signature.Recv() != nil {
		name = f.Name()
	} else if f.Pkg == nil || f.Pkg.Pkg.Path() != "bytes" && f.Pkg.Pkg.Path() != "slices" || !ast.IsExported(f.Name()) {
		return false
	} else {
		switch f.Name() {
		case "Compare", "Contains", "Count", "Equal", "EqualFold", "HasPrefix", "HasSuffix", "Index", "IndexByte", "LastIndex", "LastIndexByte", "Max", "Min":
			return true
		}
		return false
	}
	// An io.Writer must not change the bytes, even temporarily, or keep them.
	return name == "Write" && sig.Params().Len() == 1 && sig.Results().Len() == 2 && isError(sig.Results().At(1).Type())
}

// sharedElements marks the literal for a slice that a package variable holds.
// The function did not make it, so it must not write its elements.
const sharedElements = "shared"

func sharedList(e *Expr) bool { return e.Op == "list" && e.Value == sharedElements }

// lentElements returns the model of a slice of a package variable that leaves
// the instructions that look at the declaration themselves.
func (l *lowering) lentElements(v ssa.Value, c *choice) *Expr {
	s, ok := v.Type().Underlying().(*types.Slice)
	if !ok || c.key != nil || c.other.opaque || c.other.cut || c.other.length == 0 {
		return nil
	}
	if _, basic := s.Elem().Underlying().(*types.Basic); !basic || !slices.ContainsFunc(*v.Referrers(), leavesVariable) {
		return nil
	}
	e := l.tableValue(c.other)
	if e == nil || e.Op != "list" {
		return nil
	}
	e.Value = sharedElements
	return e
}

func leavesVariable(use ssa.Instruction) bool {
	switch x := use.(type) {
	case *ssa.Return, *ssa.Store, *ssa.Phi, *ssa.Convert, *ssa.MapUpdate:
		return true
	case *ssa.Call:
		b, builtin := x.Call.Value.(*ssa.Builtin)
		return !builtin || b.Name() == "append" || b.Name() == "copy"
	}
	return false
}
