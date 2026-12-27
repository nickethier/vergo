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
//   - The code can hand a pointer to code from outside. After that, it reads
//     nothing that the pointer leads to, under any name.
//
// Two names can lead to the same variable if their types allow it. What the code
// gets from outside after such a step can be anything, as always.

const (
	HandoversAssumptionKey = "handed_over"
	HandoversAssumption    = "The code writes to a struct that code from outside returned, or hands code from outside a pointer. Vergo checked that the checked code reads no such struct later under another name, and reads nothing that a pointer leads to after handing it over. The model does not describe what these structs hold at the end."
)

const (
	handsPointer = "call that hands a pointer to code from outside, which could change what it leads to"
	readsHanded  = "read of something that code from outside may have changed, because the code has handed it a pointer"
	readsWritten = "read of something that the code may have changed through another pointer"

	secondOutside = "second name for a struct from outside that the code writes to"
	handsAnything = "call that hands a pointer to code from outside, which leads to a function or an interface"
	besideHanded  = "deferred call, goroutine or function value beside a pointer that code from outside has"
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

func overlap(a, b []reference) bool {
	return slices.ContainsFunc(a, func(r reference) bool { return slices.ContainsFunc(b, r.overlaps) })
}

// handover is an instruction after which some variables may have other contents.
type handover struct {
	at      ssa.Instruction
	refs    []reference
	through ssa.Value // the pointer that a store goes through
	why     string
}

type handovers struct {
	code   []*ssa.Function
	inside map[*ssa.Function][]handover // what a call of the function does
}

// checkHandovers returns an error if a function in the call graph of root breaks
// one of the rules above.
func checkHandovers(root *ssa.Function, code *codeIndex) error {
	h := &handovers{inside: map[*ssa.Function][]handover{}}
	h.code, _ = code.reachable(root, root.Pkg.Pkg)
	for changed := true; changed; {
		changed = false
		for _, f := range h.code {
			for _, e := range h.events(f) {
				for _, r := range e.refs {
					if !slices.ContainsFunc(h.inside[f], func(o handover) bool { return o.why == e.why && slices.ContainsFunc(o.refs, r.equal) }) {
						h.inside[f] = append(h.inside[f], handover{refs: []reference{r}, why: e.why})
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
	if c == nil || c.Call.StaticCallee() != nil || structPointer(v.Type()) == nil {
		return false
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
				events = append(events, handover{v, []reference{{'p', to}}, root, readsWritten})
			}
		case *ssa.Call:
			callee := v.Call.StaticCallee()
			if callee != nil {
				if callee.Origin() != nil {
					callee = callee.Origin()
				}
				for _, e := range h.inside[callee] {
					events = append(events, handover{at: v, refs: e.refs, why: e.why})
				}
				continue
			}
			if _, builtin := v.Call.Value.(*ssa.Builtin); builtin {
				continue
			}
			for _, a := range v.Call.Args {
				if _, pointer := types.Unalias(a.Type()).Underlying().(*types.Pointer); pointer {
					refs, _ := references(a.Type())
					events = append(events, handover{at: v, refs: refs, why: readsHanded})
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
		case *ssa.Defer, *ssa.Go, *ssa.MakeClosure, *ssa.Send, *ssa.Select:
			return handoverError(inst, besideHanded)
		case *ssa.Call:
			if v.Call.StaticCallee() == nil {
				for _, a := range v.Call.Args {
					if _, known := references(a.Type()); !known && structPointer(a.Type()) != nil {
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
			if v == nil || !values[v] || harmlessUse(inst, v) {
				continue
			}
			refs, _ := references(v.Type())
			if len(refs) == 0 {
				continue
			}
			for _, e := range events {
				if e.through != nil {
					if root, _ := addressPath(v); root == e.through {
						continue // The model has the store.
					}
				}
				if overlap(refs, e.refs) && usedAfter(v, e.at, inst) {
					return handoverError(inst, e.why)
				}
			}
		}
	}
	return nil
}

// harmlessUse reports whether inst does not look at what v leads to.
func harmlessUse(inst ssa.Instruction, v ssa.Value) bool {
	if _, debug := inst.(*ssa.DebugRef); debug || nilTest(inst, v) {
		return true
	}
	switch inst.(type) {
	case *ssa.Extract, *ssa.Field:
		return true // The uses of this part count.
	}
	return false
}

// usedAfter reports whether use can run after at, with the v that was there
// before.
func usedAfter(v ssa.Value, at, use ssa.Instruction) bool {
	var made *ssa.BasicBlock
	if inst, ok := v.(ssa.Instruction); ok {
		made = inst.Block()
		if inst == at || made == at.Block() && slices.Index(made.Instrs, inst) > slices.Index(made.Instrs, at) {
			return false // at comes before v.
		}
	}
	if phi, ok := use.(*ssa.Phi); ok {
		// A phi uses v at the end of the block that it comes from.
		for i, edge := range phi.Edges {
			if edge == v {
				from := phi.Block().Preds[i]
				if follows(from.Instrs[len(from.Instrs)-1], at, made) || from == at.Block() {
					return true
				}
			}
		}
		return false
	}
	return follows(use, at, made)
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

// handsOver checks the pointers that the call c hands to code from outside.
func (l *lowering) handsOver(c *ssa.Call) error {
	for _, a := range c.Call.Args {
		if structPointer(a.Type()) == nil {
			continue
		}
		if !l.pointers {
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
	return slices.ContainsFunc([]string{handsPointer, readsHanded, readsWritten, secondOutside, handsAnything, besideHanded}, func(s string) bool {
		return strings.Contains(err.Error(), s)
	})
}
