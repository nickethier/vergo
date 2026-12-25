package core

import (
	"fmt"
	"go/types"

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
	order     order
	loops     map[fixedCall]bool
}

func newErrorSources() *errorSources {
	return &errorSources{
		map[*ssa.Function]*errorfCalls{}, map[*ssa.Function]string{}, map[*ssa.Function]bool{},
		map[*ssa.Package]map[*ssa.Global]*packageVariable{}, map[*ssa.Global]*fixedTable{}, order{}, map[fixedCall]bool{},
	}
}

// next starts another root of the same program. It keeps what takes long to
// find out and is the same for every root.
func (e *errorSources) next() *errorSources {
	n := newErrorSources()
	n.variables, n.tables, n.order, n.loops = e.variables, e.tables, e.order, e.loops
	return n
}

// errorfCalls describes the calls of fmt.Errorf in one function. Go builds an
// array for the arguments of each call. Nothing else can reach that array, so
// its instructions, the parts, have no effect besides the call.
type errorfCalls struct {
	parts   map[ssa.Instruction]bool
	refused map[ssa.Instruction]string // The first part of a call or the call, and why.
}

// errorConstructor recognizes fmt.Errorf itself, not a function that wraps it.
func errorConstructor(f *ssa.Function) bool {
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "fmt" && f.Pkg.Func("Errorf") == f
}

// errorfCalls finds the calls that only produce a non-nil error. Errorf itself
// always returns one. Formatting can still run code of the program: it calls
// the Error, String, GoString and Format methods of the arguments and of what
// they contain. That code could loop forever or change a variable.
func (g *graph) errorfCalls(f *ssa.Function, resolve func(types.Type) types.Type) *errorfCalls {
	if done := g.errors.calls[f]; done != nil {
		return done
	}
	out := &errorfCalls{map[ssa.Instruction]bool{}, map[ssa.Instruction]string{}}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			c, ok := inst.(*ssa.Call)
			if !ok || !errorConstructor(c.Call.StaticCallee()) || nilConstant(c.Call.Args[1]) {
				continue
			}
			parts, boxes := errorfParts(c)
			if parts == nil {
				out.refused[c] = "fmt.Errorf with a slice of arguments"
				continue
			}
			problem := ""
			for _, box := range boxes {
				if problem = g.formatProblem(resolve(box), map[types.Type]bool{}); problem != "" {
					break
				}
			}
			if problem != "" {
				out.refused[parts[0]], out.refused[c] = problem, problem
				continue
			}
			for _, p := range parts {
				out.parts[p] = true
			}
		}
	}
	// A specialized body can hold other argument types, so do not reuse it.
	if f.Signature.TypeParams().Len() == 0 && f.Signature.RecvTypeParams().Len() == 0 {
		g.errors.calls[f] = out
	}
	return out
}

// errorfParts returns the instructions that fill the argument array of c, in
// no particular order after the allocation, and the type of each argument that
// is not an error. It returns nil if anything else can use the array.
func errorfParts(c *ssa.Call) (parts []ssa.Instruction, boxes []types.Type) {
	whole, ok := c.Call.Args[1].(*ssa.Slice)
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
			parts, boxes = append(parts, v), append(boxes, v.X.Type())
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
			return nil, nil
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
		if sel := methods.Lookup(nil, method); sel != nil && !g.pureMethod(sel) {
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

// errorProblem explains why formatting v, an error with a model, may do more
// than build a string. The Error methods of what errors.New and fmt.Errorf
// return only read a stored string, so this follows v to other types.
func (g *graph) errorProblem(v ssa.Value, trace *errorTrace) string {
	if trace.seen[v] {
		return ""
	}
	trace.seen[v] = true
	switch v := v.(type) {
	case *ssa.Const, *ssa.UnOp:
		return "" // Only variables that hold such an error have a model.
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
	return "fmt.Errorf argument that is an error whose type Vergo cannot find"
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
// accepted fmt.Errorf call. The operands were lowered where they are computed,
// so their checks stay in the model.
func (l *lowering) errorfPart(env bindings, inst ssa.Instruction) (bool, error) {
	if l.errorf == nil {
		l.errorf = l.errorfCalls(l.f, l.resolve)
	}
	refuse := func(problem string) error {
		err := l.fail(inst, problem)
		err.message, err.feature = problem, FeatureError
		return err
	}
	if problem := l.errorf.refused[inst]; problem != "" {
		return false, refuse(problem)
	}
	if !l.errorf.parts[inst] {
		return false, nil
	}
	switch v := inst.(type) {
	case *ssa.MakeInterface:
		if !l.messageInput(env, v.X) {
			return false, refuse("fmt.Errorf argument that has no model")
		}
	case *ssa.ChangeInterface:
		if x := l.value(env, v.X); x == nil || x.Type != errorFlag {
			return false, refuse("fmt.Errorf argument that is an error of another type")
		}
		trace := &errorTrace{root: l.f, seen: map[ssa.Value]bool{}, args: map[*ssa.Parameter][]ssa.Value{}}
		if problem := l.errorProblem(v.X, trace); problem != "" {
			return false, refuse(problem)
		}
		if trace.numError {
			l.p.Erased |= erasedNumError
		}
	}
	return true, nil
}

func makesError(v ssa.Value) bool {
	c, ok := v.(*ssa.Call)
	return ok && (standardCall(c, "errors", "New") || errorConstructor(c.Call.StaticCallee()))
}
