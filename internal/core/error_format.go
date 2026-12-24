package core

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// errorSources caches what a graph knows about code that only builds errors.
type errorSources struct {
	calls     map[*ssa.Function]*errorfCalls
	methods   map[*ssa.Function]string
	variables map[*ssa.Package]map[*ssa.Global]bool
	tables    map[*ssa.Package]map[*ssa.Global]*fixedTable
}

func newErrorSources() *errorSources {
	return &errorSources{map[*ssa.Function]*errorfCalls{}, map[*ssa.Function]string{}, map[*ssa.Package]map[*ssa.Global]bool{}, map[*ssa.Package]map[*ssa.Global]*fixedTable{}}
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
			// Every error in a model comes from errors.New or fmt.Errorf, and
			// their Error methods only return a stored string.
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
	methods := types.NewMethodSet(t)
	for _, method := range []string{"Error", "String", "GoString", "Format"} {
		if sel := methods.Lookup(nil, method); sel != nil && !g.pureMethod(sel) {
			return fmt.Sprintf("fmt.Errorf may call the %s method of %s, which Vergo cannot show to be harmless", method, name)
		}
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
	}
	return true, nil
}

// errorVariable reads a package variable whose value is always a non-nil
// error, such as var ErrFull = errors.New("full").
func (l *lowering) errorVariable(v *ssa.UnOp) *Expr {
	if g, ok := v.X.(*ssa.Global); ok && v.Op == token.MUL && l.fixedError(g) {
		l.p.Erased |= erasedVariable
		return &Expr{Op: "const", Type: errorFlag, Value: "true"}
	}
	return nil
}

func (g *graph) fixedError(v *ssa.Global) bool {
	if v.Pkg == nil || !isError(derefType(v.Type())) {
		return false
	}
	fixed, ok := g.errors.variables[v.Pkg]
	if !ok {
		fixed = fixedErrors(v.Pkg)
		g.errors.variables[v.Pkg] = fixed
	}
	return fixed[v]
}

// fixedErrors finds the error variables of a package that only their own
// declaration sets, to the result of errors.New or fmt.Errorf. Any other use
// than a read disqualifies a variable, since it could lead to a write.
func fixedErrors(pkg *ssa.Package) map[*ssa.Global]bool {
	buildPackage(pkg)
	fixed := map[*ssa.Global]bool{}
	other := map[*ssa.Global]bool{}
	start := pkg.Func("init")
	for _, f := range packageFunctions(pkg) {
		if decl, ok := f.Syntax().(*ast.FuncDecl); ok && decl.Body != nil && len(f.Blocks) == 0 {
			return nil // The SSA builder failed, so a write could go unseen.
		}
		for _, b := range f.Blocks {
			for _, inst := range b.Instrs {
				if store, ok := inst.(*ssa.Store); ok && f == start {
					if v, ok := store.Addr.(*ssa.Global); ok && !fixed[v] && makesError(store.Val) {
						fixed[v] = true
						continue
					}
				}
				if load, ok := inst.(*ssa.UnOp); ok && load.Op == token.MUL {
					continue
				}
				for _, op := range inst.Operands(nil) {
					if v, ok := (*op).(*ssa.Global); ok {
						other[v] = true
					}
				}
			}
		}
	}
	for v := range other {
		delete(fixed, v)
	}
	return fixed
}

func makesError(v ssa.Value) bool {
	c, ok := v.(*ssa.Call)
	return ok && (standardCall(c, "errors", "New") || errorConstructor(c.Call.StaticCallee()))
}
