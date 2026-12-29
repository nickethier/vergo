package core

import (
	"cmp"
	"fmt"
	"go/types"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// errorSources caches what a graph knows about code that only builds errors, and
// about package variables.
type errorSources struct {
	calls     map[*ssa.Function]*errorfCalls
	methods   map[*ssa.Function]string
	codes     map[*ssa.Function]bool
	variables map[*ssa.Package]map[*ssa.Global]*packageVariable
	tables    map[*ssa.Global]*fixedTable
	computed  map[string][]*data // results of functions on constant arguments
	order     order
	loops     map[fixedCall]bool
	quiet     map[*ssa.Function]quietNotes
	elements  map[types.Type]*elementMemory     // see checkElementOrder
	steps     map[*ssa.Function][]interfaceStep // see interfaceSteps
	code      *codeIndex
	setOnce   map[*ssa.Global]bool // see setOnce
	sources   *sourceTable         // nil if the caller has only SSA
}

func newErrorSources() *errorSources {
	return &errorSources{
		map[*ssa.Function]*errorfCalls{}, map[*ssa.Function]string{}, map[*ssa.Function]bool{},
		map[*ssa.Package]map[*ssa.Global]*packageVariable{}, map[*ssa.Global]*fixedTable{},
		map[string][]*data{}, order{}, map[fixedCall]bool{}, map[*ssa.Function]quietNotes{},
		map[types.Type]*elementMemory{}, map[*ssa.Function][]interfaceStep{}, newCodeIndex(), map[*ssa.Global]bool{}, nil,
	}
}

// next starts another root of the same program. It keeps what takes long to
// find out and is the same for every root.
func (e *errorSources) next() *errorSources {
	n := newErrorSources()
	n.variables, n.tables, n.computed, n.order, n.loops = e.variables, e.tables, e.computed, e.order, e.loops
	n.sources, n.code, n.setOnce = e.sources, e.code.next(), e.setOnce
	return n
}

// withAnswers drops what depends on whether errors are only flags.
func (e *errorSources) withAnswers() *errorSources {
	n := *e
	n.calls = map[*ssa.Function]*errorfCalls{}
	return &n
}

// sourcesOf also knows the syntax of ps, which cfg loaded, and what they import.
func sourcesOf(ps []*packages.Package, cfg packages.Config) *errorSources {
	e := newErrorSources()
	e.sources = newSourceTable(ps, cfg)
	e.code.sources = e.sources
	return e
}

// errorfCalls describes the calls of fmt.Errorf and fmt.Sprintf in one
// function. Go builds an array for the arguments of each call. Nothing else can
// reach that array, so its instructions, the parts, have no effect besides the
// call. What holds for a call of fmt.Sprintf matters only if its text is
// discarded, which messageOnly decides.
type errorfCalls struct {
	parts   map[ssa.Instruction]*ssa.Call
	prints  map[*ssa.Call]bool         // calls that can print a value of an unknown type
	refused map[ssa.Instruction]string // The first part of a call or the call, and why.
	notes   quietNotes
}

// errorConstructor recognizes fmt.Errorf itself, not a function that wraps it.
func errorConstructor(f *ssa.Function) bool {
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "fmt" && f.Pkg.Func("Errorf") == f
}

// textConstructor recognizes fmt.Sprintf itself.
func textConstructor(f *ssa.Function) bool {
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "fmt" && f.Pkg.Func("Sprintf") == f
}

// errorfCalls finds the calls that only produce a text or a non-nil error.
// Errorf itself always returns one. Formatting can still run code of the program: it calls
// the Error, String, GoString and Format methods of the arguments and of what
// they contain. That code could loop forever or change a variable.
func (g *graph) errorfCalls(f *ssa.Function, resolve func(types.Type) types.Type) *errorfCalls {
	if done := g.errors.calls[f]; done != nil {
		g.note(done.notes)
		return done
	}
	out := &errorfCalls{parts: map[ssa.Instruction]*ssa.Call{}, prints: map[*ssa.Call]bool{}, refused: map[ssa.Instruction]string{}}
	defer func(before quietNotes) {
		out.notes = quietNotes{outside: g.outsideError, panics: g.panickyError}
		g.note(before)
	}(quietNotes{outside: g.outsideError, panics: g.panickyError})
	g.outsideError, g.panickyError = false, false
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			c, ok := inst.(*ssa.Call)
			if !ok || !printsText(c.Call.StaticCallee()) || nilConstant(c.Call.Args[printedList(c.Call.StaticCallee())]) {
				continue
			}
			parts, boxes := errorfParts(c)
			out.prints[c] = printsUnknown(c)
			if parts == nil {
				if !anyList(c.Call.Args[printedList(c.Call.StaticCallee())]) || writesLog(c.Call.StaticCallee()) {
					out.refused[c] = formatter(c) + " with a slice of arguments"
				}
				continue
			}
			problem := ""
			for _, box := range boxes {
				if problem = cmp.Or(g.argumentProblem(resolve(box)), logProblem(c.Call.StaticCallee(), resolve(box))); problem != "" {
					break
				}
			}
			if problem == "" && out.prints[c] && writesLog(c.Call.StaticCallee()) {
				problem = "fmt.Errorf argument of an unknown type"
			}
			for _, p := range parts {
				out.parts[p] = c
			}
			if problem != "" {
				problem = strings.Replace(problem, "fmt.Errorf", formatter(c), 1)
				out.refused[parts[0]], out.refused[c] = problem, problem
			}
		}
	}
	// A specialized body can hold other argument types, so do not reuse it.
	if f.Signature.TypeParams().Len() == 0 && f.Signature.RecvTypeParams().Len() == 0 {
		g.errors.calls[f] = out
	}
	return out
}

// formatter names the function that c calls.
func formatter(c *ssa.Call) string {
	return c.Call.StaticCallee().Pkg.Pkg.Name() + "." + c.Call.StaticCallee().Name()
}

// formats returns the call that inst prepares or is, unless the model needs the
// text that the call makes.
func (l *lowering) formats(inst ssa.Instruction) *ssa.Call {
	if l.errorf == nil {
		l.errorf = l.errorfCalls(l.f, l.resolve)
	}
	c := l.errorf.parts[inst]
	if c == nil {
		c, _ = inst.(*ssa.Call)
	}
	if c == nil || !printsText(c.Call.StaticCallee()) || textConstructor(c.Call.StaticCallee()) && !l.messageOnly(c) {
		return nil
	}
	return c
}

// errorfParts returns the instructions that fill the argument array of c, in
// no particular order after the allocation, and the type of each argument whose
// methods the call can run, except errors. It returns nil if anything else can use the array.
func errorfParts(c *ssa.Call) (parts []ssa.Instruction, boxes []types.Type) {
	whole, ok := c.Call.Args[printedList(c.Call.StaticCallee())].(*ssa.Slice)
	if !ok || whole.Low != nil || whole.High != nil || whole.Max != nil || len(*whole.Referrers()) != 1 {
		return nil, nil
	}
	array, ok := whole.X.(*ssa.Alloc)
	if !ok {
		return nil, nil
	}
	parts = []ssa.Instruction{array, whole}
	for _, ref := range *array.Referrers() {
		if ref == whole {
			continue
		}
		cell, ok := ref.(*ssa.IndexAddr)
		if !ok || len(*cell.Referrers()) != 1 {
			return nil, nil
		}
		store, ok := (*cell.Referrers())[0].(*ssa.Store)
		if !ok || store.Addr != cell {
			return nil, nil
		}
		parts = append(parts, cell, store)
		switch v := store.Val.(type) {
		case *ssa.MakeInterface:
			if len(*v.Referrers()) != 1 {
				return nil, nil
			}
			if parts = append(parts, v); !printsType(c, cell) {
				boxes = append(boxes, v.X.Type())
			}
		case *ssa.ChangeInterface:
			// errorProblem checks where the error comes from.
			if len(*v.Referrers()) != 1 || !isError(v.X.Type()) {
				return nil, nil
			}
			parts = append(parts, v)
		case *ssa.Const:
			if !v.IsNil() {
				return nil, nil
			}
		default:
			// The code has an interface already. printsUnknown looks at it.
			if !types.IsInterface(v.Type()) {
				return nil, nil
			}
		}
	}
	return parts, boxes
}

// formatProblem explains why formatting a value of type t may do more than
// build a string. It returns "" for plain data.
func (g *graph) formatProblem(t types.Type, seen map[types.Type]bool) string {
	t = types.Unalias(t)
	name := types.TypeString(t, (*types.Package).Name)
	if seen[t] {
		return fmt.Sprintf("fmt.Errorf argument of the recursive type %s", name)
	}
	if isError(t) && g.answers() {
		g.outsideError = true
		return ""
	}
	seen[t] = true
	defer delete(seen, t)
	if problem := g.methodProblem(t); problem != "" {
		return problem
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		if u.Kind() != types.UnsafePointer && u.Kind() != types.Invalid {
			return ""
		}
	case *types.Struct:
		for field := range u.Fields() {
			if problem := g.formatProblem(field.Type(), seen); problem != "" {
				return problem
			}
		}
		return ""
	case *types.Array:
		return g.formatProblem(u.Elem(), seen)
	case *types.Slice:
		return g.formatProblem(u.Elem(), seen)
	}
	return fmt.Sprintf("fmt.Errorf argument that holds a %s", name)
}

func (g *graph) methodProblem(t types.Type) string {
	methods := types.NewMethodSet(t)
	for _, method := range []string{"Error", "String", "GoString", "Format"} {
		if sel := methods.Lookup(nil, method); sel != nil && !g.pureMethod(sel) && !(g.answers() && g.quietMethod(sel)) {
			return fmt.Sprintf("fmt.Errorf may call the %s method of %s, which Vergo cannot show to be harmless", method, types.TypeString(types.Unalias(t), (*types.Package).Name))
		}
	}
	return ""
}

// errorTrace records what errorProblem has followed, and whether the answer
// rests on the errors of strconv.
type errorTrace struct {
	root     *ssa.Function // Its parameters can be any error.
	seen     map[ssa.Value]bool
	args     map[*ssa.Parameter][]ssa.Value // what the followed calls pass
	numError bool
}

// numError reports whether strconv itself makes its *NumError here. A program
// can also make one, around an error whose method does anything.
func numError(v *ssa.MakeInterface) bool {
	in, p := v.Parent().Pkg, structPointer(v.X.Type())
	if in == nil || in.Pkg.Path() != "strconv" || p == nil {
		return false
	}
	return types.TypeString(derefType(v.X.Type()), nil) == "strconv.NumError"
}

const unknownError = "fmt.Errorf argument that is an error whose type Vergo cannot find"

// errorProblem explains why formatting v, an error with a model, may do more
// than build a string. The Error methods of what errors.New and fmt.Errorf
// return only read a stored string, so this follows v to other types.
func (g *graph) errorProblem(v ssa.Value, trace *errorTrace) string {
	if trace.seen[v] {
		return ""
	}
	trace.seen[v] = true
	switch v := v.(type) {
	case *ssa.Const:
		return ""
	case *ssa.UnOp:
		if !g.answers() || g.choice(v) != nil {
			return "" // Only variables that hold such an error have a model.
		}
	case *ssa.Phi:
		for _, e := range v.Edges {
			if problem := g.errorProblem(e, trace); problem != "" {
				return problem
			}
		}
		return ""
	case *ssa.MakeInterface:
		if numError(v) {
			trace.numError = true
			return ""
		}
		return g.boxedProblem(v.X.Type())
	case *ssa.Parameter:
		if code := g.codeParams[v]; code != nil {
			return g.boxedProblem(code)
		}
		if v.Parent() == trace.root || len(trace.args[v]) == 0 {
			break
		}
		for _, a := range trace.args[v] {
			if problem := g.errorProblem(a, trace); problem != "" {
				return problem
			}
		}
		return ""
	case *ssa.Call, *ssa.Extract:
		if makesError(v) {
			return ""
		}
		c, i := resultOf(v)
		if c == nil || c.Call.StaticCallee() == nil {
			break
		}
		f := c.Call.StaticCallee()
		if f.Origin() != nil {
			f = f.Origin()
		}
		if f.Pkg == nil {
			break
		}
		buildPackage(f.Pkg)
		if len(f.Params) != len(c.Call.Args) {
			break
		}
		for i, p := range f.Params {
			if !isError(p.Type()) {
				continue
			}
			trace.args[p] = append(trace.args[p], c.Call.Args[i])
			if trace.seen[p] { // An earlier call has followed p already.
				if problem := g.errorProblem(c.Call.Args[i], trace); problem != "" {
					return problem
				}
			}
		}
		for _, b := range f.Blocks {
			if ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok {
				if problem := g.errorProblem(ret.Results[i], trace); problem != "" {
					return problem
				}
			}
		}
		return ""
	}
	return unknownError
}

// argumentProblem is formatProblem for an argument of fmt.Errorf. A pointer to a
// struct with an Error method is an error too.
func (g *graph) argumentProblem(t types.Type) string {
	if structPointer(t) != nil && types.NewMethodSet(t).Lookup(nil, "Error") != nil {
		return g.boxedProblem(t)
	}
	return g.formatProblem(t, map[types.Type]bool{})
}

// boxedProblem is formatProblem for a type that a function made into an error.
// fmt prints the struct behind an outermost pointer as well.
func (g *graph) boxedProblem(t types.Type) string {
	if structPointer(t) == nil {
		return g.formatProblem(t, map[types.Type]bool{})
	}
	if problem := g.methodProblem(t); problem != "" {
		return problem
	}
	return g.formatProblem(derefType(t), map[types.Type]bool{})
}

// pureMethod reports whether the model covers the whole method, and shows that
// it returns without a panic and without a loop. The model has no operation
// that changes a variable outside the method.
func (g *graph) pureMethod(sel *types.Selection) bool {
	obj, ok := sel.Obj().(*types.Func)
	if !ok {
		return false
	}
	f := g.program.FuncValue(obj)
	if f == nil || f.Pkg == nil {
		return false
	}
	status, done := g.errors.methods[f]
	if !done {
		g.errors.methods[f] = "running" // A method that formats its own receiver recurses.
		status = "unknown"
		buildPackage(f.Pkg) // A body that the builder leaves out is not pure.
		if p, err := g.fresh().root(f); err == nil && plainResult(p) {
			status = "pure"
		}
		g.errors.methods[f] = status
	}
	return status == "pure"
}

func (g *graph) quietMethod(sel *types.Selection) bool {
	obj, ok := sel.Obj().(*types.Func)
	return ok && g.quietFunction(g.program.FuncValue(obj))
}

func plainResult(p *Program) bool {
	s := summarizeEffects(p)
	if s.MayPanic || s.MayExhaust || s.WritesMemory {
		return false
	}
	// An erased call rests on an assumption that the caller would not report.
	var erased func(*Program) bool
	erased = func(p *Program) bool {
		if p.Erased != 0 {
			return true
		}
		for _, q := range p.Callees {
			if erased(q) {
				return true
			}
		}
		return false
	}
	return !erased(p)
}

// errorfPart skips an instruction that only prepares the arguments of an
// accepted call of fmt.Errorf or fmt.Sprintf. The operands were lowered where they are computed,
// so their checks stay in the model.
func (l *lowering) errorfPart(env bindings, inst ssa.Instruction) (bool, error) {
	c := l.formats(inst)
	if c == nil {
		return false, nil
	}
	refuse := func(problem string) error { return l.errorFail(inst, problem) }
	if problem := l.errorf.refused[inst]; problem != "" {
		return false, refuse(problem)
	}
	if l.errorf.parts[inst] == nil {
		if list := c.Call.Args[printedList(c.Call.StaticCallee())]; !nilConstant(list) && !fillsList(c) && l.value(env, list) == nil {
			return false, refuse(formatter(c) + " with a slice of arguments that has no model")
		}
		if l.errorf.prints[c] {
			l.p.Erased |= erasedPrinting
			l.graph.printsOutside = true
		}
		return false, nil
	}
	switch v := inst.(type) {
	case *ssa.Store:
		if x := v.Val; unknownBox(x) && l.value(env, x) == nil {
			return false, refuse(formatter(c) + " argument that has no model")
		}
	case *ssa.MakeInterface:
		if !l.messageInput(env, v.X) {
			return false, refuse(formatter(c) + " argument that has no model")
		}
	case *ssa.ChangeInterface:
		if x := l.value(env, v.X); x == nil || x.Type != errorFlag && x.Type != errorRecord {
			return false, refuse(formatter(c) + " argument that is an error of another type")
		}
		if printsType(c, (*v.Referrers())[0].(*ssa.Store).Addr.(*ssa.IndexAddr)) {
			return true, nil
		}
		if problem := l.formattedError(v.X); problem != "" {
			return false, refuse(strings.Replace(problem, "fmt.Errorf", formatter(c), 1))
		}
	}
	return true, nil
}

// formattedError explains why the Error method of v may do more than build a
// string. It records what the answer rests on.
func (l *lowering) formattedError(v ssa.Value) string {
	trace := &errorTrace{root: l.f, seen: map[ssa.Value]bool{}, args: map[*ssa.Parameter][]ssa.Value{}}
	problem := l.errorProblem(v, trace)
	if problem == unknownError && l.answers() {
		// The method is trusted if the error comes from outside. checked looks at
		// the methods of the errors that the graph makes.
		l.p.Erased |= erasedOutside
		l.graph.outsideError = true
		return ""
	}
	if trace.numError {
		l.p.Erased |= erasedNumError
	}
	return problem
}

// fillsList reports whether the function makes the list of arguments for c.
func fillsList(c *ssa.Call) bool {
	parts, _ := errorfParts(c)
	return parts != nil
}

func makesError(v ssa.Value) bool {
	c, ok := v.(*ssa.Call)
	return ok && (standardCall(c, "errors", "New") || errorConstructor(c.Call.StaticCallee()))
}
