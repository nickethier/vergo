package core

import (
	"go/token"
	"go/types"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// strconv.Itoa writes the digits into a local [24]byte, partly in a helper that
// gets a[:n], and makes a string of them. Programs do the same. The model of such an array is a list
// of bytes. It has no address, so each use of the array and of its parts must
// be one of these:
//
//	a[i], a[i] = x       one byte
//	string(a[i:j])       a copy
//	append(dst, a[i:j]...)
//	len(a[i:j])
//	fill(a[i:j], n)      a helper that only reads and writes the elements
//
// The helper gets a copy of the part and returns its final contents as a
// further result. The caller then puts them back. That matches Go because the
// helper has no other way to the array, and because no other argument of the
// call leads to it. A panic in the helper ends the life of the array as well.

const maxByteArray = 1024

// isByteArray reports whether v is a local array of bytes, or a parameter that
// holds a part of one, whose model is a list.
func (l *lowering) isByteArray(v ssa.Value) bool {
	switch x := v.(type) {
	case *ssa.Parameter:
		return l.lentPart(x)
	case *ssa.Alloc:
		if l.p.Writable || l.p.WritableReceiver || l.p.hasMemory() {
			return false
		}
		if ok, done := l.byteArrays[x]; done {
			return ok
		}
		if l.byteArrays == nil {
			l.byteArrays = map[*ssa.Alloc]bool{}
		}
		l.byteArrays[x] = localBytes(x)
		return l.byteArrays[x]
	}
	return false
}

func (g *graph) lentPart(x *ssa.Parameter) bool {
	return len(g.lent) != 0 && g.lent[x]
}

// hasByteArrays reports whether the function has a value with such a model.
func (l *lowering) hasByteArrays() bool {
	for _, p := range l.f.Params {
		if l.isByteArray(p) {
			return true
		}
	}
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			if a, ok := inst.(*ssa.Alloc); ok && l.isByteArray(a) {
				return true
			}
		}
	}
	return false
}

// localBytes checks every use of a. An array that nothing slices has an older
// model.
func localBytes(a *ssa.Alloc) bool {
	array, ok := derefType(a.Type()).Underlying().(*types.Array)
	if !ok || array.Len() > maxByteArray || !types.Identical(array.Elem(), types.Typ[types.Uint8]) || literalArray(a) != nil {
		return false
	}
	parts := 0
	for _, ref := range *a.Referrers() {
		switch x := ref.(type) {
		case *ssa.DebugRef:
		case *ssa.IndexAddr:
			if !elementUses(x) {
				return false
			}
		case *ssa.Slice:
			if x.Max != nil || !partUses(x) {
				return false
			}
			parts++
		case *ssa.UnOp:
			// Go's range over the indexes of an array makes a copy that nothing uses.
			if len(*x.Referrers()) != 0 {
				return false
			}
		default:
			return false
		}
	}
	return parts != 0
}

// elementUses reports whether the address of an element is only read and
// written, before the block ends.
func elementUses(cell *ssa.IndexAddr) bool {
	for _, ref := range *cell.Referrers() {
		switch x := ref.(type) {
		case *ssa.DebugRef:
			continue
		case *ssa.UnOp:
			if x.Op != token.MUL {
				return false
			}
		case *ssa.Store:
			if x.Addr != cell {
				return false
			}
		default:
			return false
		}
		if ref.Block() != cell.Block() {
			return false
		}
	}
	return true
}

// writtenNext reports whether the only use of cell is a write that no call comes
// before. The check of the write then also stands for the one that Go makes when
// it computes the address.
func writtenNext(cell *ssa.IndexAddr) bool {
	var store ssa.Instruction
	for _, ref := range *cell.Referrers() {
		if _, debug := ref.(*ssa.DebugRef); debug {
			continue
		}
		if _, ok := ref.(*ssa.Store); !ok || store != nil {
			return false
		}
		store = ref
	}
	if store == nil {
		return false
	}
	for _, inst := range cell.Block().Instrs[slices.Index(cell.Block().Instrs, ssa.Instruction(cell)):] {
		if inst == store {
			return true
		}
		if _, call := inst.(*ssa.Call); call {
			return false
		}
	}
	return false
}

// partUses reports whether a part of an array is used only in the ways listed
// above, before the block ends.
func partUses(part *ssa.Slice) bool {
	for _, ref := range *part.Referrers() {
		switch x := ref.(type) {
		case *ssa.DebugRef:
			continue
		case *ssa.Convert:
			if primitive(x.Type()) != "string" {
				return false
			}
		case *ssa.Call:
			b, builtin := x.Call.Value.(*ssa.Builtin)
			switch {
			case !builtin:
				if lentArgument(x) < 0 {
					return false
				}
			case b.Name() == "len":
			case b.Name() == "append" && len(x.Call.Args) == 2 && x.Call.Args[0] != part:
			default:
				return false
			}
		default:
			return false
		}
		if ref.Block() != part.Block() {
			return false
		}
	}
	return true
}

// lentArgument returns the index of the only argument of c that is a part of a
// local array, if the function that c calls only reads and writes its elements.
// Otherwise it returns -1.
func lentArgument(c *ssa.Call) int {
	f := c.Call.StaticCallee()
	if f == nil || f.Pkg == nil || f.Parent() != nil || f.Signature.Recv() != nil || f.Signature.Variadic() || f.Signature.TypeParams().Len() != 0 {
		return -1
	}
	at := -1
	for i, a := range c.Call.Args {
		if part, ok := a.(*ssa.Slice); ok {
			if _, local := part.X.(*ssa.Alloc); local {
				if at >= 0 {
					return -1
				}
				at = i
			}
		}
	}
	if at < 0 {
		return -1
	}
	buildPackage(f.Pkg)
	if len(f.Blocks) == 0 || len(f.Params) != len(c.Call.Args) {
		return -1
	}
	p, writes := f.Params[at], false
	for _, ref := range *p.Referrers() {
		switch x := ref.(type) {
		case *ssa.DebugRef:
		case *ssa.IndexAddr:
			if !elementUses(x) {
				return -1
			}
			writes = writes || len(appendStores(nil, x)) != 0
		case *ssa.Call:
			if b, ok := x.Call.Value.(*ssa.Builtin); !ok || b.Name() != "len" {
				return -1
			}
		default:
			return -1
		}
	}
	if !writes {
		return -1
	}
	return at
}

// lends returns the part of a local array that argument i of c lends.
func (l *lowering) lends(c *ssa.Call, i int) *ssa.Slice {
	part, ok := c.Call.Args[i].(*ssa.Slice)
	if !ok || !l.isByteArray(part.X) || lentArgument(c) != i {
		return nil
	}
	return part
}

func arrayLength(a *ssa.Alloc) int64 {
	return derefType(a.Type()).Underlying().(*types.Array).Len()
}

func asString(bytes *Expr) *Expr {
	return &Expr{Op: "byte-copy", Type: "string", Args: []*Expr{bytes}}
}

func asBytes(s *Expr) *Expr {
	return &Expr{Op: "byte-copy", Type: "[]uint8", Args: []*Expr{s}}
}

// currentPart is the text in a part of an array now.
func (l *lowering) currentPart(env bindings, part *ssa.Slice) *Expr {
	array := env[part.X]
	if array == nil {
		return nil
	}
	lo, hi := &Expr{Op: "const", Type: "int", Value: "0"}, &Expr{Op: "len", Type: "int", Args: []*Expr{array}}
	if part.Low != nil {
		lo = intBound(l.value(env, part.Low), l.p.Bits)
	}
	if part.High != nil {
		hi = intBound(l.value(env, part.High), l.p.Bits)
	}
	if lo == nil || hi == nil {
		return nil
	}
	return &Expr{Op: "substring", Type: "string", Args: []*Expr{asString(array), lo, hi}}
}

// byteArrayStep lowers an instruction that uses a local array of bytes. It
// returns the checks that the instruction makes. An instruction that is not
// handled can still read a part, whose value is then up to date.
func (l *lowering) byteArrayStep(env bindings, inst ssa.Instruction) (checks []*Expr, handled bool, err error) {
	check := func(es ...*Expr) {
		for _, e := range es {
			l.p.locations.checks[e] = l.site(inst)
			checks = append(checks, e)
		}
	}
	switch x := inst.(type) {
	case *ssa.Alloc:
		if !l.isByteArray(x) {
			return nil, false, nil
		}
		n := strconv.FormatInt(arrayLength(x), 10)
		size := &Expr{Op: "const", Type: "int", Value: n}
		env[x] = &Expr{Op: "make", Type: "[]uint8", Args: []*Expr{size, size}}
		if requiresCheck(env[x]) {
			check(env[x])
		}
		return checks, true, nil
	case *ssa.IndexAddr:
		if !l.isByteArray(x.X) {
			return nil, false, nil
		}
		index := intIndex(l.value(env, x.Index), l.p.Bits)
		env[x] = indexedRead(env[x.X], index)
		if env[x] == nil {
			return nil, true, l.fail(x, "missing collection value")
		}
		// The length never changes. A check that leaves out the writes so far
		// keeps the model of many writes in a row small.
		if writtenNext(x) {
			return nil, true, nil
		}
		if a, ok := x.X.(*ssa.Alloc); !ok {
			check(indexedRead(l.lentText, index))
		} else if e := l.boundsCheck(int(arrayLength(a)), index); e != nil {
			check(e)
		}
		return checks, true, nil
	case *ssa.Store:
		cell, ok := x.Addr.(*ssa.IndexAddr)
		if !ok || !l.isByteArray(cell.X) {
			return nil, false, nil
		}
		value := l.value(env, x.Val)
		if value == nil || value.Type != "uint8" {
			return nil, true, l.fail(x, "invalid collection store value")
		}
		e := &Expr{Op: "put", Type: "[]uint8", Args: []*Expr{env[cell.X], env[cell].Args[1], value}}
		env[cell.X] = e
		check(e)
		return checks, true, nil
	case *ssa.UnOp:
		if a, ok := x.X.(*ssa.Alloc); ok && x.Op == token.MUL && l.isByteArray(a) {
			return nil, true, nil
		}
		cell, ok := x.X.(*ssa.IndexAddr)
		if !ok || x.Op != token.MUL || !l.isByteArray(cell.X) {
			return nil, false, nil
		}
		env[x] = indexedRead(env[cell.X], env[cell].Args[1])
		check(env[x])
		return checks, true, nil
	case *ssa.Slice:
		if !l.isByteArray(x.X) {
			return nil, false, nil
		}
		if env[x] = l.currentPart(env, x); env[x] == nil {
			return nil, true, l.fail(x, "expected slice bounds no wider than an int")
		}
		check(env[x])
		return checks, true, nil
	case *ssa.Convert:
		part, ok := x.X.(*ssa.Slice)
		if !ok || !l.isByteArray(part.X) {
			return nil, false, nil
		}
		check(l.refresh(env, part)...)
		env[x] = env[part]
		return checks, true, nil
	case *ssa.Call:
		for i, a := range x.Call.Args {
			part, ok := a.(*ssa.Slice)
			if !ok || !l.isByteArray(part.X) {
				continue
			}
			check(l.refresh(env, part)...)
			if l.lends(x, i) == nil {
				continue // len and append
			}
			e, err := l.call(env, x)
			if err != nil {
				return nil, true, err
			}
			l.renderSite(e, x.Pos())
			check(e)
			check(l.putBack(env, x, part, e)...)
			return checks, true, nil
		}
	}
	return checks, false, nil
}

// refresh brings the value of a part up to date after a write to the array. The
// bounds hold as before, because the length of the array never changes.
func (l *lowering) refresh(env bindings, part *ssa.Slice) []*Expr {
	now := l.currentPart(env, part)
	if checkKey(now) == checkKey(env[part]) {
		return nil
	}
	env[part] = now
	return []*Expr{now}
}

// putBack binds the results of a helper, and replaces the part that it got by
// the text that it returned.
func (l *lowering) putBack(env bindings, c *ssa.Call, part *ssa.Slice, e *Expr) (checks []*Expr) {
	results := l.p.callee(e.ID).Results
	last := len(results) - 1
	if last == 0 {
		e.Type = results[0]
	}
	switch n := c.Call.Signature().Results().Len(); n {
	case 0:
	case 1:
		env[c] = callResult(e, results[0], 0)
	default:
		env[c] = e
	}
	whole, lo, hi := env[part].Args[0], env[part].Args[1], env[part].Args[2]
	text := callResult(e, results[last], last)
	join := func(a, b *Expr) *Expr { return &Expr{Op: "concat", Type: "string", Args: []*Expr{a, b}} }
	if part.Low != nil {
		before := &Expr{Op: "substring", Type: "string", Args: []*Expr{whole, {Op: "const", Type: "int", Value: "0"}, lo}}
		checks, text = append(checks, before), join(before, text)
	}
	if part.High != nil {
		after := &Expr{Op: "substring", Type: "string", Args: []*Expr{whole, hi, {Op: "len", Type: "int", Args: []*Expr{whole}}}}
		checks, text = append(checks, after), join(text, after)
	}
	env[part.X] = asBytes(text)
	return checks
}

// lentParameters returns the parameters that hold a part of a local array of
// the caller. There is at most one.
func (l *lowering) lentParameters() []*ssa.Parameter {
	return slices.DeleteFunc(slices.Clone(l.f.Params), func(p *ssa.Parameter) bool { return !l.lentPart(p) })
}
