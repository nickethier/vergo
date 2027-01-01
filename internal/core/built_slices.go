package core

import (
	"go/constant"
	"go/types"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// A function can build a slice with make, a literal and append, keep it in a
// loop and return it. The model is the list of its elements. It has no address
// and no capacity, so it is right only while no program can tell the
// difference. checkOwnedSlices rejects every other program.
//
// Append writes only cells after the last element of its first argument. So the
// elements of a slice can change only if it shares that memory and is longer,
// which takes another append to the same slice or a caller that kept one.

const (
	BuiltSlicesAssumptionKey = "built_slices"
	BuiltSlicesAssumption    = "A slice that the function makes or returns is modeled as the list of its elements when the function returns. Its address, its capacity and memory that it shares with an argument are not described. Nil and empty slices have the same observations. Allocation succeeds and lengths fit target int, so the model has no panic for a size that is too large to allocate."
)

// isSequence reports whether t is a slice of any kind with a model.
func isSequence(t string) bool { return isSlice(t) || isList(t) }

// sequenceElem returns the element type of a slice.
func sequenceElem(t string) string {
	if elem, ok := listElem(t); ok {
		return elem
	}
	c, _ := collectionType(t)
	return c.elem
}

// keptInLoop reports whether an ordinary loop can keep a value of type t from
// one visit to the next, and return it. A struct is a value here, also behind a
// pointer. slotStates checks those that the function changes in place. An error
// is a flag, or a struct if the code asks more about it.
func (p *Program) keptInLoop(t string) bool {
	_, record := p.Records[t]
	return carried(t) || t == errorFlag || isSequence(t) || isArray(t) || isMap(t) || record
}

func buildsSlice(e *Expr) bool {
	return e.Op == "make" || e.Op == "list" || e.Op == "append" || e.Op == "put" || e.Op == sortedList || e.Op == mapList || e.Op == mapValues
}

func (p *Program) buildsSlices() bool { return visitExpressions(p, buildsSlice) }

// literalArray returns the slice of the hidden array that Go makes for a slice
// literal, for the arguments of append and for make with a constant capacity.
// Nothing else can reach that array.
func literalArray(a *ssa.Alloc) *ssa.Slice {
	var whole *ssa.Slice
	for _, ref := range *a.Referrers() {
		switch v := ref.(type) {
		case *ssa.Slice:
			if whole != nil || v.X != a || v.Low != nil || v.Max != nil || (v.High != nil) != (a.Comment == "makeslice") {
				return nil
			}
			whole = v
		case *ssa.IndexAddr:
			if a.Comment == "makeslice" || v.X != a {
				return nil
			}
		default:
			return nil
		}
	}
	switch a.Comment {
	case "varargs", "slicelit", "makeslice":
		return whole
	}
	return nil
}

// bufferArray returns the slice of a local array that has no other use, as in
//
//	var buf [64]byte
//	return string(strconv.AppendInt(buf[:0], n, 10))
//
// Each run of the variable's declaration makes a new array, and at most one
// slice of it. So the slice is what make returns, with the length of the array
// as its capacity.
func bufferArray(a *ssa.Alloc) *ssa.Slice {
	if _, ok := derefType(a.Type()).Underlying().(*types.Array); !ok {
		return nil
	}
	var whole *ssa.Slice
	for _, ref := range *a.Referrers() {
		v, ok := ref.(*ssa.Slice)
		if !ok || whole != nil || v.Low != nil && !intLiteral(v.Low, 0) || v.Max != nil {
			return nil
		}
		whole = v
	}
	if whole == nil || reaches(whole, whole, a) {
		return nil
	}
	return whole
}

// literalCell returns what the literal stores at addr, whose type is t. Each
// part is stored at most once, before the array becomes a slice.
func (l *lowering) literalCell(env bindings, addr ssa.Value, t string, whole *ssa.Slice) *Expr {
	before := func(b *ssa.BasicBlock) bool { return b.Dominates(whole.Block()) }
	var out *Expr
	for _, ref := range *addr.Referrers() {
		switch v := ref.(type) {
		case *ssa.Store:
			if v.Addr != addr || out != nil || !before(v.Block()) {
				return nil
			}
			if out = l.withNil(env, v.Val, l.value(env, v.Val), t); out == nil || out.Type != t {
				return nil
			}
		case *ssa.FieldAddr:
			if out == nil {
				out = l.zeroRecord(t)
			}
			if out == nil {
				return nil
			}
			path, ok := l.modelPath(t, []int{v.Field})
			if !ok {
				return nil
			}
			if len(*v.Referrers()) == 0 {
				continue
			}
			field := l.literalCell(env, v, l.p.Records[t].Fields[path[0]].Type, whole)
			if field == nil {
				return nil
			}
			if out = l.updateRecord(out, path, field); out == nil {
				return nil
			}
		default:
			return nil
		}
	}
	return out
}

// buildSlice lowers the instructions that make a slice or append to one. The
// result is nil if inst is not one of them.
func (l *lowering) buildSlice(env bindings, inst ssa.Instruction) (e *Expr, handled bool, err error) {
	if l.p.Writable || l.p.hasMemory() {
		return nil, false, nil
	}
	switch v := inst.(type) {
	case *ssa.Alloc:
		return nil, l.literalPart(v), nil
	case *ssa.IndexAddr:
		a, ok := v.X.(*ssa.Alloc)
		return nil, ok && l.literalPart(a), nil
	case *ssa.FieldAddr, *ssa.Store:
		addr, ok := inst.(ssa.Value)
		if store, isStore := inst.(*ssa.Store); isStore {
			addr, ok = store.Addr, true
		}
		for {
			f, nested := addr.(*ssa.FieldAddr)
			if !nested {
				break
			}
			addr = f.X
		}
		cell, element := addr.(*ssa.IndexAddr)
		if !ok || !element {
			return nil, false, nil
		}
		a, ok := cell.X.(*ssa.Alloc)
		return nil, ok && l.literalPart(a), nil
	case *ssa.MakeSlice:
		if t := l.argument(v.Type()); isSequence(t) {
			n, m := intBound(l.value(env, v.Len), l.p.Bits), intBound(l.value(env, v.Cap), l.p.Bits)
			if n == nil || m == nil {
				return nil, true, l.fail(v, "expected slice sizes no wider than an int")
			}
			return &Expr{Op: "make", Type: t, Args: []*Expr{n, m}}, true, nil
		}
	case *ssa.Slice:
		a, ok := v.X.(*ssa.Alloc)
		if !ok || !l.literalPart(a) {
			return nil, false, nil
		}
		t := l.argument(v.Type())
		size := a.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Array).Len()
		if buffer := literalArray(a) == nil; buffer || a.Comment == "makeslice" {
			n := intBound(l.value(env, v.High), l.p.Bits)
			if v.High == nil {
				n = &Expr{Op: "const", Type: "int", Value: strconv.FormatInt(size, 10)}
			}
			if n == nil {
				return nil, true, l.fail(v, "expected slice sizes no wider than an int")
			}
			return &Expr{Op: "make", Type: t, Args: []*Expr{n, {Op: "const", Type: "int", Value: strconv.FormatInt(size, 10)}}}, true, nil
		}
		if size == 0 {
			return &Expr{Op: "const", Type: t, Value: "[]"}, true, nil
		}
		if size > maxIRSize || !l.work.charge(int(size), maxIRSize) {
			return nil, true, l.fail(v, "slice literal that is too long").because(errLimit)
		}
		elem := sequenceElem(t)
		e := &Expr{Op: "list", Type: t, Args: make([]*Expr, size)}
		for _, ref := range *a.Referrers() {
			cell, ok := ref.(*ssa.IndexAddr)
			if !ok {
				continue
			}
			c, ok := cell.Index.(*ssa.Const)
			if !ok {
				return nil, true, l.fail(v, "slice of an array")
			}
			i, _ := constant.Int64Val(c.Value)
			x := l.literalCell(env, cell, elem, v)
			if x == nil || e.Args[i] != nil {
				return nil, true, l.fail(v, "slice literal with an element that has no model")
			}
			e.Args[i] = x
		}
		for i := range e.Args {
			if e.Args[i] == nil {
				e.Args[i] = l.zeroField(elem, map[string]*Expr{})
			}
		}
		return e, true, nil
	case *ssa.Call:
		b, ok := v.Call.Value.(*ssa.Builtin)
		if !ok || b.Name() != "append" || len(v.Call.Args) != 2 {
			return nil, false, nil
		}
		t := l.argument(v.Type())
		if !isSequence(t) {
			return nil, false, nil
		}
		base, tail := l.value(env, v.Call.Args[0]), l.value(env, v.Call.Args[1])
		if base == nil || tail == nil || base.Type != t {
			return nil, true, l.fail(v, "append to or of a slice without a model")
		}
		if tail.Type == "string" && t == "[]uint8" {
			tail = &Expr{Op: "byte-copy", Type: t, Args: []*Expr{tail}}
		}
		if tail.Type != t {
			return nil, true, l.fail(v, "append of another type")
		}
		return &Expr{Op: "append", Type: t, Args: []*Expr{base, tail}}, true, nil
	}
	return nil, false, nil
}

// storesElement reports whether the function stores to an element of x or to a
// field of one.
func storesElement(x ssa.Value) bool { return len(elementStores(x)) != 0 }

func elementStores(x ssa.Value) (stores []ssa.Instruction) {
	if x.Referrers() == nil {
		return nil
	}
	for _, ref := range *x.Referrers() {
		if a, ok := ref.(*ssa.IndexAddr); ok && a.X == x {
			stores = appendStores(stores, a)
		}
	}
	return stores
}

// appendStores adds the stores to addr and to its fields.
func appendStores(stores []ssa.Instruction, addr ssa.Value) []ssa.Instruction {
	for _, ref := range *addr.Referrers() {
		switch v := ref.(type) {
		case *ssa.Store:
			if v.Addr == addr {
				stores = append(stores, v)
			}
		case *ssa.FieldAddr:
			stores = appendStores(stores, v)
		}
	}
	return stores
}

func isPointer(v ssa.Value) bool {
	_, ok := v.Type().Underlying().(*types.Pointer)
	return ok
}

// makes reports whether x is a call of make, a slice literal, a copy with
// append([]T(nil), xs...) or append([]T{}, xs...), the bytes of a text or the
// result of a function that makes it.
func (l *lowering) makes(x ssa.Value) bool {
	switch v := x.(type) {
	case *ssa.MakeSlice:
		return true
	case *ssa.Slice:
		a, ok := v.X.(*ssa.Alloc)
		return ok && l.literalPart(a)
	case *ssa.Call: // append([]int(nil), xs...) copies xs.
		b, ok := v.Call.Value.(*ssa.Builtin)
		return ok && b.Name() == "append" && (nilConstant(v.Call.Args[0]) || emptyLiteral(v.Call.Args[0])) || !ok && l.returnsNew(v, v.Type())
	case *ssa.Convert:
		return l.typ(v.X.Type()) == "string" && l.typ(v.Type()) == "[]uint8"
	case *ssa.Extract:
		c, ok := v.Tuple.(*ssa.Call)
		return ok && l.returnsNew(c, v.Type())
	}
	return false
}

// returnsNew reports whether nothing else leads to the elements of a slice of
// type t that c returns, as for strings.Split.
func (l *lowering) returnsNew(c *ssa.Call, t types.Type) bool {
	s, ok := l.resolve(t).Underlying().(*types.Slice)
	return ok && l.errors.memoryOf(s.Elem()).returnsOwn(c.Call.StaticCallee())
}

// emptyLiteral reports whether x is []T{}, which has no room for an element.
func emptyLiteral(x ssa.Value) bool {
	s, ok := x.(*ssa.Slice)
	if !ok {
		return false
	}
	a, ok := s.X.(*ssa.Alloc)
	if !ok {
		return false
	}
	array, ok := a.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Array)
	return ok && array.Len() == 0
}

// exclusive reports whether every store to an element of x, a slice that the
// function makes, happens before anything else can hold x. Until then, x names
// the current contents.
func (l *lowering) exclusive(x ssa.Value) bool {
	stores := elementStores(x)
	var holders []ssa.Instruction
	for _, ref := range *x.Referrers() {
		switch v := ref.(type) {
		case *ssa.IndexAddr:
			continue
		case *ssa.DebugRef, *ssa.Return:
			continue
		case *ssa.Call:
			// The callee does not write x, but it can put x in its result or in
			// a struct that it has a pointer to.
			if t := l.argument(v.Type()); carried(t) && !slices.ContainsFunc(v.Call.Args, isPointer) {
				continue
			}
		}
		holders = append(holders, ref)
	}
	made := x.(ssa.Instruction)
	return !slices.ContainsFunc(holders, func(h ssa.Instruction) bool {
		return slices.ContainsFunc(stores, func(s ssa.Instruction) bool { return reaches(h, s, made) })
	})
}

// reaches reports whether some path leads from one instruction to another
// without executing made again, which would make a new slice.
func reaches(from, to, made ssa.Instruction) bool {
	seen := map[*ssa.BasicBlock]bool{}
	var walk func([]ssa.Instruction, *ssa.BasicBlock) bool
	walk = func(rest []ssa.Instruction, b *ssa.BasicBlock) bool {
		for _, inst := range rest {
			switch inst {
			case to:
				return true
			case made:
				return false
			}
		}
		return slices.ContainsFunc(b.Succs, func(next *ssa.BasicBlock) bool {
			if seen[next] {
				return false
			}
			seen[next] = true
			return walk(next.Instrs, next)
		})
	}
	b := from.Block()
	return walk(b.Instrs[slices.Index(b.Instrs, from)+1:], b)
}

func (l *lowering) literalPart(a *ssa.Alloc) bool {
	whole := literalArray(a)
	if whole == nil && !l.isByteArray(a) {
		whole = bufferArray(a)
	}
	return whole != nil && isSequence(l.argument(whole.Type()))
}
