package core

import (
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Several checks look at every function that a root can reach. In a large module
// most roots reach the same functions, and a scan checks thousands of roots. A
// codeIndex therefore keeps what the body of each function says, so that it is
// read once for all of them.

// codeNotes is what one function body says on its own.
type codeNotes struct {
	body      bool // The function has one.
	uses      []codeUse
	locks     []any // see ownLocks
	usesLocks bool  // It calls a method of a lock.
	defers    bool  // It has a go or defer statement.
}

// codeUse is a function that the body calls, or that it uses as a value.
type codeUse struct {
	f     *ssa.Function
	value bool
}

type codeIndex struct {
	sources *sourceTable
	shared  *codeFacts // about the functions of the program
	own     *codeFacts // about the copies made for one root
}

type codeFacts struct {
	data     map[*data]string  // see errorSources.dataKey
	names    map[string]string // see errorSources.dataKey
	copies   []func()          // drop the copies, see copier.release
	notes    map[*ssa.Function]*codeNotes
	touched  map[touchedLocks]map[any]bool // see lockCheck.touched
	checked  map[touchedLocks]error        // see lockCheck.function
	fields   map[types.Type][]types.Type   // see codeIndex.fieldTypes
	variants map[variantCall]*ssa.Function // see errorSources.variantMethod
}

// variantCall is a type and a method of an interface that holds it.
type variantCall struct {
	held   types.Type
	method *types.Func
}

// touchedLocks is a function, and the module whose locks matter.
type touchedLocks struct {
	f      *ssa.Function
	module string
}

func newCodeFacts() *codeFacts {
	return &codeFacts{map[*data]string{}, map[string]string{}, nil, map[*ssa.Function]*codeNotes{}, map[touchedLocks]map[any]bool{}, map[touchedLocks]error{}, map[types.Type][]types.Type{}, map[variantCall]*ssa.Function{}}
}

func newCodeIndex() *codeIndex { return &codeIndex{shared: newCodeFacts(), own: newCodeFacts()} }

// next starts another root. It drops the copies made for the last one.
func (x *codeIndex) next() *codeIndex {
	return &codeIndex{sources: x.sources, shared: x.shared, own: newCodeFacts()}
}

// release drops the copies made for the root, after it has its model.
func (x *codeIndex) release() {
	for _, drop := range x.own.copies {
		drop()
	}
	x.own.copies = nil
}

// code returns the index for the functions of g. knownInterfaces changes them for
// one attempt, which shares nothing with the others.
func (g *graph) code() *codeIndex {
	if g.readOnly.concrete != nil {
		return newCodeIndex()
	}
	return g.errors.code
}

func (x *codeIndex) facts(f *ssa.Function) *codeFacts {
	if x.sources != nil && f.Pkg != nil && x.sources.packages[f.Pkg.Pkg] != nil {
		return x.shared
	}
	return x.own
}

func (x *codeIndex) notes(f *ssa.Function) *codeNotes {
	known := x.facts(f).notes
	n := known[f]
	if n == nil {
		n = readNotes(f)
		known[f] = n
	}
	return n
}

func readNotes(f *ssa.Function) *codeNotes {
	buildBody(f)
	n := &codeNotes{body: len(f.Blocks) != 0}
	seen := map[codeUse]bool{}
	use := func(g *ssa.Function, value bool) {
		if g == nil {
			return
		}
		if g.Origin() != nil {
			g = g.Origin()
		}
		if u := (codeUse{g, value}); !seen[u] {
			seen[u] = true
			n.uses = append(n.uses, u)
		}
	}
	boxed := map[types.Type]bool{}
	var operands []*ssa.Value
	for inst := range instructions(f) {
		var called *ssa.Value
		if c, ok := inst.(ssa.CallInstruction); ok {
			called = &c.Common().Value
			_, isLock, _ := lockCall(c.Common())
			n.usesLocks = n.usesLocks || isLock
			_, call := inst.(*ssa.Call)
			n.defers = n.defers || !call
		}
		operands = inst.Operands(operands[:0])
		for _, v := range operands {
			if g, ok := (*v).(*ssa.Function); ok {
				use(g, v != called)
			}
		}
		if x, ok := inst.(*ssa.MakeInterface); ok && !boxed[x.X.Type()] {
			boxed[x.X.Type()] = true
			for sel := range types.NewMethodSet(x.X.Type()).Methods() {
				if m, ok := sel.Obj().(*types.Func); ok {
					use(f.Prog.FuncValue(m.Origin()), true)
				}
			}
		}
	}
	n.uses = slices.Clip(n.uses)
	n.locks = ownLocks(f)
	return n
}

// reachable returns the functions in the module of home that f can run, and those
// among them that the code uses as values, also through an interface. Code from
// elsewhere can reach a lock of the module only through such values. Vergo rejects
// the locks that it has itself.
func (x *codeIndex) reachable(f *ssa.Function, home *types.Package) (order []*ssa.Function, values map[*ssa.Function]bool) {
	values = map[*ssa.Function]bool{}
	seen := map[*ssa.Function]bool{}
	near := map[*ssa.Package]bool{}
	var add func(f *ssa.Function, value bool)
	add = func(f *ssa.Function, value bool) {
		if value {
			values[f] = true
		}
		if seen[f] {
			return
		}
		seen[f] = true
		if f.Pkg == nil {
			// The wrapper of a method has no package.
			if obj, ok := f.Object().(*types.Func); ok {
				if g := f.Prog.FuncValue(obj); g != nil {
					if g.Origin() != nil {
						g = g.Origin()
					}
					add(g, value)
				}
			}
			return
		}
		same, ok := near[f.Pkg]
		if !ok {
			same = sameModule(f.Pkg.Pkg, home)
			near[f.Pkg] = same
		}
		if !same {
			return
		}
		n := x.notes(f)
		if !n.body {
			return
		}
		order = append(order, f)
		for _, u := range n.uses {
			add(u.f, u.value)
		}
	}
	if f.Origin() != nil {
		f = f.Origin()
	}
	add(f, false)
	return order, values
}
