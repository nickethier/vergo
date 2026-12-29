package core

import (
	"go/token"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A service often gets a struct from a store, changes it and hands it back. The
// store can keep the pointer, change what it leads to, and return the same
// pointer again. So a pointer is a value here, as in pointer_values.go, under
// two more rules, which handovers checks for the whole call graph:
//
//   - The code can write to a struct that code from outside returned. After that,
//     it reads the struct only through the same variable.
//   - The code can hand a pointer, slice or map to code from outside, also inside
//     a struct. After that, it reads nothing that they lead to, under any name.
//     It can still use the length of a slice, cut it and hand it over again.
//
// Two names can lead to the same variable if their types allow it. What the code
// gets from outside after such a step can be anything, as always.

const (
	HandoversAssumptionKey = "handed_over"
	HandoversAssumption    = "The code writes to a struct that code from outside returned, or hands code from outside a pointer, slice or map. Vergo checked that the checked code reads no such struct later under another name, and reads nothing that a pointer, slice or map leads to after handing it over. The model does not describe what these hold at the end."
)

const (
	handsPointer = "call that hands a pointer to code from outside, which could change what it leads to"
	readsHanded  = "read of something that code from outside may have changed, because the code has handed it a pointer, slice or map to it"
	readsWritten = "read of something that the code may have changed through another pointer"

	secondOutside = "second name for a struct from outside that the code writes to"
	handsAnything = "call that hands a pointer, slice or map to code from outside, which leads to a function or an interface"
	besideHanded  = "deferred call, goroutine or function value beside something that code from outside has"
)

// A reference is how a value leads to a variable: a pointer leads to any
// variable of its type, a slice only to elements of arrays.
type reference struct {
	kind byte // 'p', 's' or 'm'
	to   types.Type
}

// references lists the ways from a value of type t to a variable. It reports
// false if t can lead to anything.
func references(t types.Type) (refs []reference, known bool) {
	known = true
	var seen []types.Type
	var visit func(types.Type)
	add := func(kind byte, to types.Type) {
		r := reference{kind, types.Unalias(to)}
		if !slices.ContainsFunc(refs, r.equal) {
			refs = append(refs, r)
		}
	}
	visit = func(t types.Type) {
		t = types.Unalias(t)
		if isTime(t) || zoneHandle(t) || isError(t) || slices.ContainsFunc(seen, func(s types.Type) bool { return types.Identical(s, t) }) {
			return
		}
		seen = append(seen, t)
		if len(seen) > maxIRSize {
			known = false
			return
		}
		switch u := t.Underlying().(type) {
		case *types.Basic:
			known = known && u.Kind() != types.UnsafePointer
		case *types.Pointer:
			add('p', u.Elem())
			visit(u.Elem())
		case *types.Slice:
			add('s', u.Elem())
			visit(u.Elem())
		case *types.Map:
			add('m', t)
			visit(u.Key())
			visit(u.Elem())
		case *types.Array:
			visit(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				visit(f.Type())
			}
		case *types.Tuple:
			for v := range u.Variables() {
				visit(v.Type())
			}
		default:
			known = false
		}
	}
	visit(t)
	return refs, known
}

// contentReferences lists the references in what a pointer, slice or map of type
// t leads to directly.
func contentReferences(t types.Type) []reference {
	switch u := types.Unalias(t).Underlying().(type) {
	case *types.Pointer:
		refs, _ := references(u.Elem())
		return refs
	case *types.Slice:
		refs, _ := references(u.Elem())
		return refs
	case *types.Map:
		refs, _ := references(types.NewTuple(types.NewParam(0, nil, "", u.Key()), types.NewParam(0, nil, "", u.Elem())))
		return refs
	}
	refs, _ := references(t)
	return refs
}

func (r reference) equal(o reference) bool { return r.kind == o.kind && sameLayout(r.to, o.to) }

// sameLayout reports whether a pointer to one type can become a pointer to the
// other. It ignores the names of types.
func sameLayout(a, b types.Type) bool {
	return types.Identical(types.Unalias(a).Underlying(), types.Unalias(b).Underlying())
}

// overlaps reports whether two references can lead to the same variable, or to a
// variable and a part of it.
func (r reference) overlaps(o reference) bool {
	if r.kind == 'm' || o.kind == 'm' {
		return r.equal(o)
	}
	return sameLayout(r.to, o.to) || r.inside(o.to) || o.inside(r.to)
}

// inside reports whether r can lead to a part of a variable of type t.
func (r reference) inside(t types.Type) bool {
	switch u := types.Unalias(t).Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if r.kind == 'p' && sameLayout(r.to, f.Type()) || r.inside(f.Type()) {
				return true
			}
		}
	case *types.Array:
		return sameLayout(r.to, u.Elem()) || r.inside(u.Elem())
	}
	return false
}

// reaches reports whether r can lead to the variable at the address v, to a part
// of it, or to a variable with it inside. Two variables in Go are apart or one
// is inside the other. So r leads to a variable on the way from the outermost one
// that the code names to v, to a part of v, or to something around all of it.
func (r reference) reaches(v ssa.Value) bool {
	p, ok := v.Type().Underlying().(*types.Pointer)
	if !ok || r.kind == 'm' {
		return true
	}
	if r.inside(p.Elem()) {
		return true
	}
	for {
		to := v.Type().Underlying().(*types.Pointer).Elem()
		switch x := v.(type) {
		case *ssa.FieldAddr:
			// The elements of a slice are elements of an array, and no fields.
			if r.kind != 's' && sameLayout(r.to, to) {
				return true
			}
			v = x.X
			continue
		case *ssa.IndexAddr:
			if sameLayout(r.to, to) {
				return true
			}
			if isPointerType(x.X.Type()) {
				v = x.X
				continue
			}
		}
		return sameLayout(r.to, to) || (reference{'p', to}).inside(r.to)
	}
}

func overlap(a, b []reference) bool {
	return slices.ContainsFunc(a, func(r reference) bool { return slices.ContainsFunc(b, r.overlaps) })
}

// handover is an instruction after which some variables may have other contents.
type handover struct {
	at      ssa.Instruction
	refs    []reference
	through ssa.Value // the pointer that a store goes through
	fresh   roots     // refs only lead to this memory, which the function made
	within  bool      // refs only lead to memory that the call at at made
	why     string
}

type handovers struct {
	code    []*ssa.Function
	inside  map[*ssa.Function][]handover // what a call of the function does
	results map[functionResult]bool      // see returnsMade
}

// checkHandovers returns an error if a function in the call graph of root breaks
// one of the rules above.
func checkHandovers(root *ssa.Function, code *codeIndex) error {
	h := &handovers{inside: map[*ssa.Function][]handover{}, results: map[functionResult]bool{}}
	h.code, _ = code.reachable(root, root.Pkg.Pkg)
	for changed := true; changed; {
		changed = false
		for _, f := range h.code {
			for _, e := range h.events(f) {
				for _, r := range e.refs {
					within := e.within || e.fresh != nil
					if !slices.ContainsFunc(h.inside[f], func(o handover) bool {
						return o.why == e.why && o.within == within && slices.ContainsFunc(o.refs, r.equal)
					}) {
						h.inside[f] = append(h.inside[f], handover{refs: []reference{r}, within: within, why: e.why})
						changed = true
					}
				}
			}
		}
	}
	for _, f := range h.code {
		if err := h.function(f); err != nil {
			return err
		}
	}
	return nil
}

// fromOutside reports whether v is a pointer that code from outside returned.
func fromOutside(v ssa.Value) bool {
	c, _ := resultOf(v)
	if c == nil || structPointer(v.Type()) == nil {
		return false
	}
	if f := c.Call.StaticCallee(); f != nil {
		kind, _ := standFor(f)
		return kind != ""
	}
	_, builtin := c.Call.Value.(*ssa.Builtin)
	return !builtin
}

func (h *handovers) events(f *ssa.Function) (events []handover) {
	for inst := range instructions(f) {
		switch v := inst.(type) {
		case *ssa.Store:
			if root, _ := addressPath(v.Addr); fromOutside(root) {
				to := root.Type().Underlying().(*types.Pointer).Elem()
				events = append(events, handover{at: v, refs: []reference{{'p', to}}, through: root, why: readsWritten})
			}
		case *ssa.Call:
			callee := v.Call.StaticCallee()
			if kind, _ := standFor(callee); callee != nil && kind == "" {
				if callee.Origin() != nil {
					callee = callee.Origin()
				}
				for _, e := range h.inside[callee] {
					events = append(events, handover{at: v, refs: e.refs, within: e.within, why: e.why})
				}
				continue
			}
			if _, builtin := v.Call.Value.(*ssa.Builtin); builtin {
				continue
			}
			for _, a := range v.Call.Args {
				refs, known := references(a.Type())
				if len(refs) == 0 {
					continue
				}
				// a leads to this memory directly, and to the rest through what is there.
				made := h.rootsOf(a).made()
				if !known && !onlyValues(a) {
					made = nil
				}
				if made == nil {
					events = append(events, handover{at: v, refs: refs, why: readsHanded})
					continue
				}
				events = append(events, handover{at: v, refs: refs[:1], why: readsHanded, fresh: made})
				if inner := contentReferences(a.Type()); len(inner) != 0 {
					events = append(events, handover{at: v, refs: inner, why: readsHanded})
				}
			}
		}
	}
	return events
}

func handoverError(inst ssa.Instruction, why string) error {
	e := (&lowering{f: inst.Parent(), p: &Program{}}).fail(inst, why)
	e.feature = FeaturePointer
	return e
}

func (h *handovers) function(f *ssa.Function) error {
	events := h.events(f)
	if len(events) == 0 {
		return nil
	}
	values := map[ssa.Value]bool{}
	for _, v := range f.Params {
		values[v] = true
	}
	for inst := range instructions(f) {
		switch v := inst.(type) {
		case *ssa.Defer:
			if h.reaches(v, events) {
				return handoverError(inst, besideHanded)
			}
		case *ssa.Go, *ssa.MakeClosure, *ssa.Send, *ssa.Select:
			return handoverError(inst, besideHanded)
		case *ssa.Call:
			if kind, _ := standFor(v.Call.StaticCallee()); v.Call.StaticCallee() == nil || kind != "" {
				for _, a := range v.Call.Args {
					if refs, known := references(a.Type()); !known && len(refs) != 0 && !leadsToValues(a.Type()) && !onlyValues(a) {
						return handoverError(inst, handsAnything)
					}
				}
			}
		}
		if v, ok := inst.(ssa.Value); ok {
			values[v] = true
		}
		for _, x := range inst.Operands(nil) {
			if g, ok := (*x).(*ssa.Global); ok {
				values[g] = true
			}
		}
	}
	if f.Parent() != nil || len(f.FreeVars) != 0 {
		return handoverError(events[0].at, besideHanded)
	}
	for _, e := range events {
		if e.through != nil {
			if err := writtenThrough(e.through); err != nil {
				return err
			}
		}
	}
	for inst := range instructions(f) {
		for _, x := range inst.Operands(nil) {
			v := *x
			if r, ok := v.(*ssa.Range); ok {
				v = r.X // Each step of a loop reads the map.
			}
			if v == nil || !values[v] || harmlessUse(inst, v) {
				continue
			}
			refs, _ := references(v.Type())
			if len(refs) == 0 {
				continue
			}
			at := variableRead(inst, v)
			if at != nil {
				if privateVariable(v) {
					continue
				}
				refs = []reference{*at}
			}
			from := h.rootsOf(v)
			for _, e := range events {
				if at == nil && overlap(contentReferences(v.Type()), e.refs) {
					e.fresh, e.within = nil, false // v can lead there through what is in it.
				}
				if from.apart(e.fresh) {
					continue
				}
				if e.through != nil {
					if root, _ := addressPath(v); root == e.through {
						continue // The model has the store.
					}
				}
				if at != nil && at.kind == 'p' && !slices.ContainsFunc(e.refs, func(r reference) bool { return r.reaches(v) }) {
					continue
				}
				if overlap(refs, e.refs) && keepsOld(v, e, handedUse{inst, nil}, map[valueUse]bool{}) {
					return handoverError(inst, e.why)
				}
			}
		}
	}
	return nil
}

// reaches reports whether the deferred call d could read something that the code
// has handed over by the time it runs, or hand over more.
func (h *handovers) reaches(d *ssa.Defer, events []handover) bool {
	callee := d.Call.StaticCallee()
	if callee == nil || len(h.inside[callee]) != 0 {
		return true
	}
	for _, a := range d.Call.Args {
		refs, known := references(a.Type())
		if !known || slices.ContainsFunc(events, func(e handover) bool { return overlap(refs, e.refs) }) {
			return true
		}
	}
	return false
}

// leadsToValues reports whether a value of type t leads only to values that
// references knows, and to interfaces from outside, whose contents the code
// never reads. Only slices and maps lead there, because the model of a pointer
// has the same rule for every field.
func leadsToValues(t types.Type) bool {
	seen := map[types.Type]bool{}
	var visit func(t types.Type) bool
	visit = func(t types.Type) bool {
		t = types.Unalias(t)
		if seen[t] || isTime(t) || isError(t) {
			return true
		}
		seen[t] = true
		if types.IsInterface(t) {
			return isDependency(t)
		}
		switch u := t.Underlying().(type) {
		case *types.Basic:
			return u.Kind() != types.UnsafePointer
		case *types.Slice:
			return visit(u.Elem())
		case *types.Array:
			return visit(u.Elem())
		case *types.Map:
			return visit(u.Key()) && visit(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				if !visit(f.Type()) {
					return false
				}
			}
			return true
		case *types.Pointer:
			_, known := references(t)
			return known
		}
		return false
	}
	return visit(t)
}

// onlyValues reports whether v is the list that Go makes for arguments of type
// any, as in log("order stored", id, total), and each is a plain value. No code
// from outside can call a method of the checked code through it.
func onlyValues(v ssa.Value) bool {
	if isNil(v) {
		return true
	}
	s, ok := v.(*ssa.Slice)
	if !ok {
		return false
	}
	a, ok := s.X.(*ssa.Alloc)
	if !ok {
		return false
	}
	for _, ref := range usesOf(a) {
		if ref == ssa.Instruction(s) {
			continue
		}
		at, ok := ref.(*ssa.IndexAddr)
		if !ok {
			return false
		}
		for _, use := range usesOf(at) {
			store, ok := use.(*ssa.Store)
			if !ok || store.Addr != at {
				return false
			}
			switch x := store.Val.(type) {
			case *ssa.Const:
			case *ssa.ChangeInterface:
				if !isError(x.X.Type()) {
					return false
				}
			case *ssa.MakeInterface:
				t := types.Unalias(x.X.Type())
				if isTime(t) || isDuration(t) {
					continue
				}
				if _, basic := t.Underlying().(*types.Basic); !basic || t.Underlying() == types.Typ[types.UnsafePointer] || types.NewMethodSet(t).Len() != 0 {
					return false
				}
			default:
				return false
			}
		}
	}
	return true
}

// harmlessUse reports whether inst does not look at what v leads to.
func harmlessUse(inst ssa.Instruction, v ssa.Value) bool {
	if _, debug := inst.(*ssa.DebugRef); debug || nilTest(inst, v) {
		return true
	}
	switch use := inst.(type) {
	case *ssa.Extract, *ssa.Field, *ssa.Phi, *ssa.ChangeType:
		return true // The uses of the result count, see keepsOld.
	case *ssa.Slice:
		return use.X == v
	case *ssa.Store:
		// A pointer in a private variable counts where the code reads it again.
		return privateVariable(use.Addr)
	case *ssa.FieldAddr:
		return true
	case *ssa.IndexAddr:
		return use.X == v
	case *ssa.Call:
		if f := use.Call.StaticCallee(); f != nil {
			kind, _ := standFor(f)
			return kind != ""
		} else if use.Call.Value == v {
			return false
		}
		if b, builtin := use.Call.Value.(*ssa.Builtin); builtin {
			_, slice := types.Unalias(v.Type()).Underlying().(*types.Slice)
			return slice && (b.Name() == "len" || b.Name() == "cap")
		}
		return true // Code from outside gets it once more.
	}
	return false
}

// keepsOld reports whether v can lead to something that e handed over when use
// runs after e. Either v is from before, or it got its pointers after e from
// another value that is, or from a variable that such a value leads to. A variable
// can be older than the memory that e handed over, and still have a pointer to it.
func keepsOld(v ssa.Value, e handover, use handedUse, seen map[valueUse]bool) bool {
	if _, null := v.(*ssa.Const); null {
		return false
	}
	if usedAfter(v, e.at, use) && !e.within && !older(v, e.fresh, e.at) {
		return true
	}
	read := e
	read.fresh, read.within = nil, false
	any := e.fresh == nil && !e.within
	if seen[valueUse{v, use, any}] {
		return false
	}
	seen[valueUse{v, use, any}] = true
	switch x := v.(type) {
	case *ssa.Extract:
		return keepsOld(x.Tuple, e, handedUse{x, nil}, seen)
	case *ssa.Field:
		return keepsOld(x.X, e, handedUse{x, nil}, seen)
	case *ssa.ChangeType:
		return keepsOld(x.X, e, handedUse{x, nil}, seen)
	case *ssa.Slice:
		return keepsOld(x.X, e, handedUse{x, nil}, seen)
	case *ssa.FieldAddr:
		return keepsOld(x.X, e, handedUse{x, nil}, seen)
	case *ssa.IndexAddr:
		return keepsOld(x.X, e, handedUse{x, nil}, seen)
	case *ssa.Lookup:
		return keepsOld(x.X, read, handedUse{x, nil}, seen)
	case *ssa.UnOp:
		return x.Op == token.MUL && keepsOld(x.X, read, handedUse{x, nil}, seen)
	case *ssa.Alloc:
		return slices.ContainsFunc(storesTo(x), func(s *ssa.Store) bool {
			refs, _ := references(s.Val.Type())
			return len(refs) != 0 && keepsOld(s.Val, e, handedUse{s, nil}, seen)
		})
	case *ssa.Phi:
		for i, edge := range x.Edges {
			if keepsOld(edge, e, handedUse{x, x.Block().Preds[i]}, seen) && comesThrough(x, i, use) {
				return true
			}
		}
	}
	return false
}

// handedUse is an instruction that uses a value. A phi uses it at the end of the
// block from.
type handedUse struct {
	inst ssa.Instruction
	from *ssa.BasicBlock
}

type valueUse struct {
	v   ssa.Value
	use handedUse
	any bool // nothing is known about the age of the memory
}

// variableRead returns the variable or map that inst reads through v. What the
// result leads to counts where the code uses the result, see keepsOld.
func variableRead(inst ssa.Instruction, v ssa.Value) *reference {
	switch use := inst.(type) {
	case *ssa.UnOp:
		if p, ok := v.Type().Underlying().(*types.Pointer); ok && use.Op == token.MUL {
			return &reference{'p', types.Unalias(p.Elem())}
		}
	case *ssa.Lookup:
		if _, ok := v.Type().Underlying().(*types.Map); ok && use.X == v {
			return &reference{'m', types.Unalias(v.Type())}
		}
	}
	return nil
}

// storesTo lists the stores to the variable at v and to its parts, as far as the
// code names them after v.
func storesTo(v ssa.Value) (out []*ssa.Store) {
	for _, ref := range usesOf(v) {
		switch use := ref.(type) {
		case *ssa.Store:
			if use.Addr == v {
				out = append(out, use)
			}
		case *ssa.FieldAddr:
			out = append(out, storesTo(use)...)
		case *ssa.IndexAddr:
			out = append(out, storesTo(use)...)
		}
	}
	return out
}

// privateVariable reports whether v is the address of a local variable, or of a
// part of one, whose address the function gives to nothing else. Code from
// outside cannot change it.
func privateVariable(v ssa.Value) bool {
	for {
		switch x := v.(type) {
		case *ssa.FieldAddr:
			v = x.X
			continue
		case *ssa.IndexAddr:
			if !isPointerType(x.X.Type()) {
				return false
			}
			v = x.X
			continue
		}
		break
	}
	a, ok := v.(*ssa.Alloc)
	if !ok {
		return false
	}
	var keeps func(v ssa.Value) bool
	keeps = func(v ssa.Value) bool {
		for _, ref := range usesOf(v) {
			switch use := ref.(type) {
			case *ssa.DebugRef:
			case *ssa.UnOp:
				if use.Op != token.MUL {
					return false
				}
			case *ssa.Store:
				if use.Val == v {
					return false
				}
			case *ssa.FieldAddr:
				if !keeps(use) {
					return false
				}
			case *ssa.IndexAddr:
				if !keeps(use) {
					return false
				}
			default:
				return false
			}
		}
		return true
	}
	return keeps(a)
}

// roots are the parameters and the instructions that made the memory which a
// pointer, slice or map leads to directly. It is nil if they are not all known.
type roots map[ssa.Value]bool

func (h *handovers) rootsOf(v ssa.Value) roots {
	out, seen := roots{}, map[ssa.Value]bool{}
	var visit func(v ssa.Value) bool
	visit = func(v ssa.Value) bool {
		if seen[v] {
			return true
		}
		seen[v] = true
		switch x := v.(type) {
		case *ssa.Const:
			return true // nil
		case *ssa.Parameter, *ssa.Alloc, *ssa.MakeSlice, *ssa.MakeMap:
			out[v] = true
			return true
		case *ssa.ChangeType:
			return visit(x.X)
		case *ssa.Slice:
			return withoutRoom(x) || visit(x.X)
		case *ssa.FieldAddr:
			return visit(x.X)
		case *ssa.IndexAddr:
			return visit(x.X)
		case *ssa.Extract:
			if c, ok := x.Tuple.(*ssa.Call); ok && h.returnsMade(c.Call.StaticCallee(), x.Index) {
				out[c] = true
				return true
			}
		case *ssa.Phi:
			for _, e := range x.Edges {
				if !visit(e) {
					return false
				}
			}
			return true
		case *ssa.Call:
			if b, ok := x.Call.Value.(*ssa.Builtin); ok && b.Name() == "append" {
				out[v] = true
				return visit(x.Call.Args[0])
			}
			if h.returnsMade(x.Call.StaticCallee(), 0) {
				out[v] = true
				return true
			}
		}
		return false
	}
	if !visit(v) {
		return nil
	}
	return out
}

// returnsMade reports whether the result i of f leads directly only to memory that
// the call made, as the result of slices.Clone does.
func (h *handovers) returnsMade(f *ssa.Function, i int) bool {
	if f == nil || standsFor(f) != "" || i >= f.Signature.Results().Len() || !leadsAway(f.Signature.Results().At(i).Type()) {
		return false
	}
	key := functionResult{f, i}
	if made, ok := h.results[key]; ok {
		return made
	}
	h.results[key] = false // for a function that calls itself
	if f.Pkg != nil {
		buildPackage(f.Pkg)
	}
	if len(f.Blocks) == 0 {
		return false
	}
	for _, b := range f.Blocks {
		if r, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok && h.rootsOf(r.Results[i]).made() == nil {
			return false
		}
	}
	h.results[key] = true
	return true
}

type functionResult struct {
	f *ssa.Function
	i int
}

// leadsAway reports whether a value of type t is a pointer, slice or map.
func leadsAway(t types.Type) bool {
	switch types.Unalias(t).Underlying().(type) {
	case *types.Pointer, *types.Slice, *types.Map:
		return true
	}
	return false
}

// withoutRoom reports whether v is a slice such as xs[:0:0], which leads to no
// element, and to which append adds none in place.
func withoutRoom(v ssa.Value) bool {
	s, ok := v.(*ssa.Slice)
	if !ok || s.Max == nil {
		return false
	}
	c, ok := s.Max.(*ssa.Const)
	return ok && c.Int64() == 0
}

// made returns r if the function made all of it.
func (r roots) made() roots {
	for v := range r {
		if _, param := v.(*ssa.Parameter); param {
			return nil
		}
	}
	return r
}

// apart reports whether r and the memory in made cannot be the same. A parameter
// is older than what the function made.
func (r roots) apart(made roots) bool {
	if r == nil || made == nil {
		return false
	}
	for v := range r {
		if made[v] {
			return false
		}
	}
	return true
}

// older reports whether the pointer at the start of the address v was there before
// the function made the memory that it handed over at at, so that it leads
// somewhere else. This is only about the last run of v before at.
func older(v ssa.Value, made roots, at ssa.Instruction) bool {
	for {
		if x, ok := v.(*ssa.FieldAddr); ok {
			v = x.X
			continue
		}
		if x, ok := v.(*ssa.IndexAddr); ok {
			v = x.X
			continue
		}
		break
	}
	had, ok := v.(ssa.Instruction)
	if !ok || len(made) == 0 {
		return false
	}
	for m := range made {
		// Each way to at passes v and then m, so the last run of m came after the
		// last run of v before at.
		if inst, ok := m.(ssa.Instruction); !ok || !runsBefore(had, inst) || !runsBefore(inst, at) {
			return false
		}
	}
	return true
}

// runsBefore reports whether every way to b passes a first.
func runsBefore(a, b ssa.Instruction) bool {
	if a.Block() == b.Block() {
		return slices.Index(a.Block().Instrs, a) < slices.Index(b.Block().Instrs, b)
	}
	return a.Block().Dominates(b.Block())
}

// usedAfter reports whether use can run after at, with the v that was there
// before.
func usedAfter(v ssa.Value, at ssa.Instruction, use handedUse) bool {
	var made *ssa.BasicBlock
	if inst, ok := v.(ssa.Instruction); ok {
		made = inst.Block()
		if inst == at || made == at.Block() && slices.Index(made.Instrs, inst) > slices.Index(made.Instrs, at) {
			return false // at comes before v.
		}
	}
	return feasiblyFollows(use, at, made)
}

// writtenThrough checks that the only name for the struct behind p in the model
// is p, because a store changes only what the model has under this name.
func writtenThrough(p ssa.Value) error {
	var visit func(v ssa.Value) error
	visit = func(v ssa.Value) error {
		for _, ref := range usesOf(v) {
			switch use := ref.(type) {
			case *ssa.FieldAddr:
				if err := visit(use); err != nil {
					return err
				}
				continue
			case *ssa.UnOp:
				if use.Op == token.MUL {
					continue
				}
			case *ssa.Store:
				if use.Addr == v && use.Val != v {
					continue
				}
			case *ssa.Return:
				if v == p {
					continue
				}
			case *ssa.Call:
				if v == p && !keepsPointer(use.Call.Signature()) {
					continue
				}
			case *ssa.BinOp:
				if nilTest(use, v) {
					continue
				}
			}
			return handoverError(ref, secondOutside)
		}
		return nil
	}
	return visit(p)
}

// keepsPointer reports whether a function of the checked code can return a
// pointer that it got.
func keepsPointer(sig *types.Signature) bool {
	for v := range sig.Results().Variables() {
		if isError(v.Type()) {
			continue
		}
		if refs, known := references(v.Type()); len(refs) != 0 || !known {
			return true
		}
	}
	return false
}

// handsOver checks the pointers, slices and maps that the call c hands to code
// from outside.
func (l *lowering) handsOver(c *ssa.Call) error {
	for _, a := range c.Call.Args {
		if sharedPart(l.resolve(a.Type())) == "" {
			continue
		}
		if structPointer(a.Type()) != nil && !l.pointers {
			l.refused = true
			return l.fail(c, handsPointer)
		}
		if err := l.checkedHandovers(); err != nil {
			return err
		}
	}
	return nil
}

func (l *lowering) checkedHandovers() error {
	if !l.handedOver {
		if err := checkHandovers(l.start, l.code()); err != nil {
			return err
		}
		l.handedOver = true
	}
	l.p.Erased |= erasedHandover
	return nil
}

// outsideStore lowers a store to a struct that code from outside returned.
func (l *lowering) outsideStore(env bindings, v *ssa.Store) (handled bool, err error) {
	root, path := addressPath(v.Addr)
	if !l.pointers || l.unknown == nil || !fromOutside(root) || env[root] == nil {
		return false, nil
	}
	if err := l.checkedHandovers(); err != nil {
		return true, err
	}
	p, val := env[root], l.value(env, v.Val)
	if l.field(p, pointerFlag).Op != answerOp {
		return false, nil // It is the result of a known function.
	}
	if val == nil {
		return true, l.fail(v, "unresolved stored value")
	}
	if !nonNil(l.facts, l.field(p, pointerFlag)) {
		return true, l.fail(v, "store through a pointer that may be nil")
	}
	old := l.field(p, pointerValue)
	path, ok := l.modelPath(old.Type, path)
	if !ok {
		return true, l.fail(v, "store to a field that is not modeled")
	}
	next := l.updateRecord(old, path, val)
	if next == nil {
		return true, l.fail(v, "unsupported local storage or address use")
	}
	env[root] = &Expr{Op: "struct", Type: p.Type, Args: []*Expr{l.field(p, pointerFlag), next}}
	return true, nil
}

// saysHandedOver reports whether err is about a rule in this file.
func saysHandedOver(err error) bool {
	return slices.ContainsFunc([]string{handsPointer, readsHanded, readsWritten, secondOutside, handsAnything, besideHanded, "Go does not order"}, func(s string) bool {
		return strings.Contains(err.Error(), s)
	})
}
