package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// The model reads an element where SSA does, but Go leaves the order open
// between the read and a call in the same statement, as in
//
//	xs := l.Xs
//	return xs[0], l.Set(5)
//
// The gc compiler reads xs[0] after the call. unorderedWrite finds such a read
// if it names the struct. checkElementOrder finds it for every slice that may
// share its elements with one that the call changes.

const unorderedElement = "Go does not order an element read against a call that may change the element in the same statement"

func (l *lowering) checkElementOrder() error {
	type access struct {
		inst  ssa.Instruction
		slice ssa.Value
		at    []ast.Node
	}
	var reads []access
	var calls []*ssa.Call
	called := map[token.Pos]bool{}
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.Call:
				if f, ok := v.Call.Value.(*ssa.Builtin); ok && !slices.Contains([]string{"append", "copy", "clear"}, f.Name()) {
					continue
				}
				calls = append(calls, v)
				called[v.Pos()] = true
			case *ssa.UnOp:
				if a := sliceElement(v.X); v.Op == token.MUL && a != nil && !rangeElement(v) {
					reads = append(reads, access{inst: v, slice: a.X})
				}
			case *ssa.Convert:
				if _, ok := v.X.Type().Underlying().(*types.Slice); ok && !l.isByteArrayPart(v.X) {
					reads = append(reads, access{inst: v, slice: v.X})
				}
			}
		}
	}
	if len(reads) == 0 {
		return nil
	}
	for i, r := range reads {
		pos := r.inst.Pos()
		if load, ok := r.inst.(*ssa.UnOp); ok {
			pos = readPosition(load)
		}
		reads[i].at = syntaxAt(l.f.Syntax(), pos)
	}
	known := map[types.Type]*elementChanges{}
	for _, c := range calls {
		at := syntaxAt(l.f.Syntax(), c.Pos())
		for _, r := range reads {
			if elementSequenced(r.at, at, c.Pos(), called) {
				continue
			}
			elem := r.slice.Type().Underlying().(*types.Slice).Elem()
			w := known[elem]
			if w == nil {
				w = &elementChanges{elementMemory: l.errors.memoryOf(elem), done: map[*ssa.Function]bool{}, messages: l.messageMethods()}
				known[elem] = w
			}
			if w.changes(c, r.slice) {
				if c.Call.IsInvoke() && isError(c.Call.Value.Type()) && !l.errorTexts() && !l.messageOnly(c) {
					return l.fail(c, noMessage).because(errMessage) // A model with messages knows more, see messageMethods.
				}
				return l.fail(c, unorderedElement).because(errHandover)
			}
		}
	}
	return nil
}

func (l *lowering) isByteArrayPart(v ssa.Value) bool {
	part, ok := v.(*ssa.Slice)
	return ok && l.isByteArray(part.X)
}

// checkByteArrayOrder does the same for a local array of bytes and a call that
// gets a part of it.
func (l *lowering) checkByteArrayOrder() error {
	reads := map[ssa.Value][][]ast.Node{}
	called := map[token.Pos]bool{}
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.Call:
				if _, builtin := v.Call.Value.(*ssa.Builtin); !builtin {
					called[v.Pos()] = true
				}
			case *ssa.UnOp:
				if a, ok := v.X.(*ssa.IndexAddr); ok && l.isByteArray(a.X) {
					reads[a.X] = append(reads[a.X], syntaxAt(l.f.Syntax(), readPosition(v)))
				}
			case *ssa.Convert:
				if l.isByteArrayPart(v.X) {
					array := v.X.(*ssa.Slice).X
					reads[array] = append(reads[array], syntaxAt(l.f.Syntax(), v.Pos()))
				}
			}
		}
	}
	if len(reads) == 0 {
		return nil
	}
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			c, ok := inst.(*ssa.Call)
			if !ok {
				continue
			}
			for i := range c.Call.Args {
				part := l.lends(c, i)
				if part == nil {
					continue
				}
				at := syntaxAt(l.f.Syntax(), c.Pos())
				for _, read := range reads[part.X] {
					if !elementSequenced(read, at, c.Pos(), called) {
						return l.fail(c, unorderedElement).because(errHandover)
					}
				}
			}
		}
	}
	return nil
}

// elementSequenced is sequenced for the read of an element. Go also orders the
// read if the call computes its operands, as in xs[next()], or if the read is an
// operand of an earlier call, as in f(xs[0]) + next(). Go orders the two calls.
func elementSequenced(read, call []ast.Node, pos token.Pos, called map[token.Pos]bool) bool {
	if sequenced(read, call, pos) {
		return true
	}
	if len(read) == 0 || len(call) == 0 {
		return false
	}
	if slices.Contains(call, read[len(read)-1]) {
		return true
	}
	return slices.ContainsFunc(read, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		return ok && called[c.Lparen] && c.End() <= pos
	})
}

// sliceElement returns the address of the slice element that addr leads into,
// or nil.
func sliceElement(addr ssa.Value) *ssa.IndexAddr {
	root, _ := arrayPath(addr)
	a, _ := root.(*ssa.IndexAddr)
	return a
}

// elementChanges finds the calls that can change elements of one type.
type elementChanges struct {
	*elementMemory
	done     map[*ssa.Function]bool
	writes   *elementWrites
	messages []*ssa.Function // the Error methods that a call through type error can run, see messageMethods
}

// elementMemory finds the values that may lead to the same elements of one type.
// Its answers depend only on the functions, so all models of a root share them.
type elementMemory struct {
	elem   types.Type
	code   *codeIndex
	reach  map[types.Type]bool // see reaches
	shared map[*ssa.Function]*sharedMemory
	own    map[*ssa.Function]bool // see returnsOwn
}

// changes reports whether c can change an element of xs.
func (w *elementChanges) changes(c *ssa.Call, xs ssa.Value) bool {
	m := w.memory(c.Parent())
	if !w.reachesArgument(c, func(a ssa.Value) bool { return m.find(a) == m.find(xs) }) {
		return false
	}
	if addr := heldBy(xs); addr != nil {
		// The other fields of a struct hold slices of their own.
		root, path := addressPath(addr)
		if f, ok := receiverCall(c, root); ok && !slices.ContainsFunc(receiverWrites(f, map[*ssa.Function]bool{}), func(to []int) bool { return overlaps(path, to) }) {
			return false
		}
	}
	if w.writes == nil {
		w.writes = &elementWrites{elem: w.elem, code: w.code}
		w.writes.visit(c.Parent())
	}
	return w.writesArgument(c)
}

// reachesArgument reports whether found holds for something that c gets and
// through which it can change elements.
func (w *elementChanges) reachesArgument(c *ssa.Call, found func(ssa.Value) bool) bool {
	args := c.Call.Args
	switch c.Call.Value.(type) {
	case *ssa.Builtin:
		args = args[:min(1, len(args))]
	case *ssa.Function:
	default:
		args = append(slices.Clone(args), c.Call.Value)
	}
	return slices.ContainsFunc(args, func(a ssa.Value) bool { return w.reaches(a.Type()) && found(a) })
}

// writesArgument reports whether c can change an element that it gets.
func (w *elementChanges) writesArgument(c *ssa.Call) bool {
	if b, ok := c.Call.Value.(*ssa.Builtin); ok {
		switch b.Name() {
		case "append":
			return w.writes.slice(c.Call.Args[0].Type()) && w.writes.shortens
		case "copy", "clear":
			return w.writes.slice(c.Call.Args[0].Type())
		}
		return false
	}
	if w.messages != nil && c.Call.IsInvoke() && isError(c.Call.Value.Type()) {
		return slices.ContainsFunc(w.messages, w.writesFunction)
	}
	f := c.Call.StaticCallee()
	return f == nil || w.writesFunction(f)
}

func (w *elementChanges) writesFunction(f *ssa.Function) bool {
	if f == nil {
		return true
	}
	if found, ok := w.done[f]; ok {
		return found
	}
	w.done[f] = false
	w.done[f] = w.writesInput(f)
	return w.done[f]
}

// writesInput reports whether f can change an element that it did not make.
func (w *elementChanges) writesInput(f *ssa.Function) bool {
	if standsFor(f) != "" {
		return true
	}
	if f.Pkg != nil {
		buildPackage(f.Pkg)
	}
	if len(f.Blocks) == 0 {
		return true
	}
	m := w.memory(f)
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.Store:
				root, _ := arrayPath(v.Addr)
				a, ok := root.(*ssa.IndexAddr)
				if ok && w.writes.slice(a.X.Type()) && m.input(a.X) {
					return true
				}
				// The function may have the address of the element.
				if p, ok := root.Type().Underlying().(*types.Pointer); ok && types.Identical(p.Elem(), w.elem) && m.input(root) {
					return true
				}
			case *ssa.Call:
				if w.reachesArgument(v, m.input) && w.writesArgument(v) {
					return true
				}
			}
		}
	}
	return false
}

func (e *errorSources) memoryOf(elem types.Type) *elementMemory {
	w := e.elements[elem]
	if w == nil {
		w = &elementMemory{elem: elem, code: e.code, shared: map[*ssa.Function]*sharedMemory{}, own: map[*ssa.Function]bool{}, reach: map[types.Type]bool{}}
		e.elements[elem] = w
	}
	return w
}

func (w *elementMemory) reaches(t types.Type) bool {
	found, ok := w.reach[t]
	if !ok {
		found = reachesElement(t, w.elem, map[types.Type]bool{})
		w.reach[t] = found
	}
	return found
}

// reachesElement reports whether code with a value of type t can change an
// element of a slice of elem.
func reachesElement(t, elem types.Type, seen map[types.Type]bool) bool {
	if seen[t] {
		return false
	}
	seen[t] = true
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	case *types.Slice:
		return types.Identical(u.Elem(), elem) || reachesElement(u.Elem(), elem, seen)
	case *types.Pointer:
		if types.Identical(u.Elem(), elem) {
			return true
		}
		if a, ok := u.Elem().Underlying().(*types.Array); ok && types.Identical(a.Elem(), elem) {
			return true
		}
		return reachesElement(u.Elem(), elem, seen)
	case *types.Array:
		return reachesElement(u.Elem(), elem, seen)
	case *types.Map:
		return reachesElement(u.Key(), elem, seen) || reachesElement(u.Elem(), elem, seen)
	case *types.Struct:
		for f := range u.Fields() {
			if reachesElement(f.Type(), elem, seen) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for v := range u.Variables() {
			if reachesElement(v.Type(), elem, seen) {
				return true
			}
		}
		return false
	}
	return true // An interface or a function can hide anything.
}

// sharedMemory groups the values of a function that may lead to the same
// elements. Two inputs are in different groups, as elsewhere in the model:
// checkOwnedSlices rejects a caller that passes the same slice twice.
type sharedMemory struct {
	parent map[ssa.Value]ssa.Value
	inputs map[ssa.Value]bool
	known  bool // false while memory still looks at the function
}

func (m *sharedMemory) find(v ssa.Value) ssa.Value {
	for m.parent[v] != nil {
		v = m.parent[v]
	}
	return v
}

func (m *sharedMemory) union(a, b ssa.Value) {
	if a, b = m.find(a), m.find(b); a != b {
		m.parent[a] = b
	}
}

// input reports whether v may lead to memory that the function did not make.
func (m *sharedMemory) input(v ssa.Value) bool { return m.inputs[m.find(v)] }

// returnsOwn reports whether f returns only elements that it made, as
// slices.Clone does.
func (w *elementMemory) returnsOwn(f *ssa.Function) bool {
	if f == nil || standsFor(f) != "" {
		return false
	}
	if own, ok := w.own[f]; ok {
		return own
	}
	w.own[f] = false // for a function that calls itself
	if f.Pkg != nil {
		buildPackage(f.Pkg)
	}
	if len(f.Blocks) == 0 {
		return false
	}
	m := w.memory(f)
	if !m.known {
		return false // f calls itself through other functions.
	}
	for _, b := range f.Blocks {
		if r, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok && slices.ContainsFunc(r.Results, func(v ssa.Value) bool { return w.reaches(v.Type()) && m.input(v) }) {
			return false
		}
	}
	w.own[f] = true
	return true
}

func (w *elementMemory) memory(f *ssa.Function) *sharedMemory {
	if m := w.shared[f]; m != nil {
		return m
	}
	m := &sharedMemory{parent: map[ssa.Value]ssa.Value{}, inputs: map[ssa.Value]bool{}}
	w.shared[f] = m
	var outside []ssa.Value
	for _, p := range f.Params {
		outside = append(outside, p)
	}
	for _, v := range f.FreeVars {
		outside = append(outside, v)
	}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			var group []ssa.Value
			if v, ok := inst.(ssa.Value); ok {
				if withoutRoom(v) {
					continue
				}
				group = append(group, v)
			}
			if c, ok := inst.(*ssa.Call); ok && w.reaches(c.Type()) && w.returnsOwn(c.Call.StaticCallee()) {
				group = nil // The result leads to nothing that the call got.
			}
			for _, x := range inst.Operands(nil) {
				group = append(group, *x)
				if g, ok := (*x).(*ssa.Global); ok {
					outside = append(outside, g)
				}
			}
			if c, ok := inst.(*ssa.Call); ok && !w.reaches(w.elem) {
				if _, ok := c.Call.Value.(*ssa.Builtin); ok && len(c.Call.Args) != 0 {
					group = []ssa.Value{c, c.Call.Args[0]} // append and copy only copy the elements of the rest.
				}
			}
			group = slices.DeleteFunc(group, func(v ssa.Value) bool {
				switch v.(type) {
				case nil, *ssa.Const, *ssa.Function, *ssa.Builtin:
					return true
				}
				return !w.reaches(v.Type())
			})
			switch inst.(type) {
			case *ssa.Return, *ssa.If, *ssa.Jump, *ssa.Panic:
				continue
			}
			for _, v := range group[min(1, len(group)):] {
				m.union(group[0], v)
			}
		}
	}
	for _, v := range outside {
		m.inputs[m.find(v)] = true
	}
	m.known = true
	return m
}
