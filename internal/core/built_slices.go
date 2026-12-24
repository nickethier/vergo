package core

import (
	"fmt"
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
// one visit to the next.
func keptInLoop(t string) bool { return carried(t) || isSequence(t) }

func buildsSlice(e *Expr) bool { return e.Op == "make" || e.Op == "list" || e.Op == "append" }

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
			if out = l.value(env, v.Val); out == nil || out.Type != t {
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
	if l.p.Writable || l.p.WritableReceiver || l.p.hasMemory() {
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
			n, m := l.value(env, v.Len), l.value(env, v.Cap)
			if n == nil || m == nil || n.Type != "int" || m.Type != "int" {
				return nil, true, l.fail(v, "expected int slice sizes")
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
		if a.Comment == "makeslice" {
			n := l.value(env, v.High)
			if n == nil || n.Type != "int" {
				return nil, true, l.fail(v, "expected int slice sizes")
			}
			return &Expr{Op: "make", Type: t, Args: []*Expr{n, {Op: "const", Type: "int", Value: strconv.FormatInt(size, 10)}}}, true, nil
		}
		if size == 0 {
			return &Expr{Op: "const", Type: t, Value: "[]"}, true, nil
		}
		if size > maxIRSize || !l.work.charge(int(size), maxIRSize) {
			return nil, true, l.fail(v, "slice literal that is too long")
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
		if root := sliceRoot(base); root.Op != "slot" && !l.p.newSlice(root, map[*Program][]bool{}) {
			return nil, true, l.fail(v, "append to a slice that something else may reach")
		}
		return &Expr{Op: "append", Type: t, Args: []*Expr{base, tail}}, true, nil
	}
	return nil, false, nil
}

func (l *lowering) literalPart(a *ssa.Alloc) bool {
	whole := literalArray(a)
	return whole != nil && isSequence(l.argument(whole.Type()))
}

// sliceRoot returns the slice whose memory e can share, which e extends by zero
// or more appends. Append to a literal copies it, so that one is new.
func sliceRoot(e *Expr) *Expr {
	for e.Op == "append" && e.Args[0].Op != "const" && e.Args[0].Op != "list" {
		e = e.Args[0]
	}
	return e
}

// newSlice reports whether e, which sliceRoot returned, is a slice that p made
// itself or got from a callee that made it and kept no other way to reach it.
// The other slice results of a callee can only be read. Slots are up to the
// caller.
func (p *Program) newSlice(e *Expr, known map[*Program][]bool) bool {
	result := 0
	switch e.Op {
	case "const", "list", "make", "append", "byte-copy":
		return true
	case "call":
	case "extract":
		result, e = e.ID, e.Args[0]
	default:
		return false
	}
	callee := p.callee(e.ID)
	owned, ok := known[callee]
	if !ok {
		if o, err := callee.sliceOwnership(known); err == nil {
			owned = o.results
		}
		known[callee] = owned
	}
	return owned != nil && owned[result]
}

// checkOwnedSlices checks that a list describes each slice in p. It repeats on
// the IR what the comment at the top of this file needs: append extends only
// slices that nothing but p can reach, and extends each at most once on a path.
func (p *Program) checkOwnedSlices() error {
	_, err := p.sliceOwnership(map[*Program][]bool{})
	return err
}

// ownership records which slots and results are slices that p made and that no
// other slot or result can hold.
type ownership struct {
	p              *Program
	known          map[*Program][]bool // Owned results of callees.
	budget         int
	slots, results []bool
	changed        bool
}

type extension struct{ base, result string }

func (p *Program) sliceOwnership(known map[*Program][]bool) (*ownership, error) {
	o := &ownership{p: p, known: known, budget: 1 << 20, slots: make([]bool, len(p.Slots)), results: make([]bool, len(p.Results))}
	if p.HasStorage() || !slices.ContainsFunc(slices.Concat(p.Results, p.Slots), isSequence) && !p.buildsSlices() {
		return o, nil
	}
	if !p.readsLists() {
		if p.buildsSlices() {
			return nil, fmt.Errorf("slice made in an unsupported context")
		}
		return o, nil
	}
	if len(p.Blocks) != 0 {
		return nil, fmt.Errorf("slice made in an unsupported context")
	}
	for i, t := range p.Slots {
		o.slots[i] = isSequence(t)
	}
	for i, t := range p.Results {
		o.results[i] = isSequence(t)
	}
	// Assume that every slot is owned and drop those that are not, until every
	// visit keeps the rest.
	for {
		o.changed = false
		for _, n := range []*Node{p.Entry, p.Step} {
			if err := o.exits(n); err != nil {
				return nil, err
			}
		}
		if !o.changed {
			break
		}
	}
	for _, n := range []*Node{p.Entry, p.Step} {
		if err := o.appends(n, nil); err != nil {
			return nil, err
		}
	}
	return o, nil
}

func (o *ownership) charge() error {
	if o.budget--; o.budget < 0 {
		return fmt.Errorf("excessive slice ownership check")
	}
	return nil
}

func (o *ownership) owned(root *Expr) bool {
	return root.Op == "slot" && o.slots[root.ID] || o.p.newSlice(root, o.known)
}

// exits drops the slots and results that some exit does not own.
func (o *ownership) exits(n *Node) error {
	if n == nil {
		return nil
	}
	if n.Kind == "branch" {
		if err := o.exits(n.Yes); err != nil {
			return err
		}
		return o.exits(n.No)
	}
	state := o.results
	if n.Kind == "next" {
		state = o.slots
	} else if n.Kind != "return" {
		return nil
	}
	held := map[string]int{}
	for _, e := range n.Values {
		if err := o.hold(e, held); err != nil {
			return err
		}
	}
	for i, e := range n.Values {
		if !state[i] {
			continue
		}
		// An empty literal has no memory to share.
		root := sliceRoot(e)
		if root.Op != "const" && (!o.owned(root) || held[checkKey(root)] != 1) {
			state[i], o.changed = false, true
		}
	}
	return nil
}

// appends checks every append on each path from n. The earlier ones on the path
// are in extended.
func (o *ownership) appends(n *Node, extended []extension) error {
	if n == nil {
		return nil
	}
	extended = slices.Clone(extended)
	exprs := slices.Concat(n.Checks, n.Values)
	if n.Cond != nil {
		exprs = append(exprs, n.Cond)
	}
	for _, e := range exprs {
		if err := o.visit(e, &extended); err != nil {
			return err
		}
	}
	if err := o.appends(n.Yes, extended); err != nil {
		return err
	}
	return o.appends(n.No, extended)
}

func (o *ownership) visit(e *Expr, extended *[]extension) error {
	if err := o.charge(); err != nil {
		return err
	}
	for _, a := range e.Args {
		if err := o.visit(a, extended); err != nil {
			return err
		}
	}
	if e.Op != "append" {
		return nil
	}
	if !o.owned(sliceRoot(e)) {
		return fmt.Errorf("append to a slice that something else may reach")
	}
	switch e.Args[0].Op {
	case "const", "list":
		return nil // It has no spare capacity, so append copies it.
	}
	x := extension{checkKey(e.Args[0]), checkKey(e)}
	for _, y := range *extended {
		if y.base == x.base && y.result != x.result {
			return fmt.Errorf("two appends to one slice may write the same memory")
		}
	}
	*extended = append(*extended, x)
	return nil
}

// hold counts the root of each slice that e can hold, also inside structs, in
// elements and in what a call can return from its arguments.
func (o *ownership) hold(e *Expr, held map[string]int) error {
	if err := o.charge(); err != nil {
		return err
	}
	if t := e.Type; carried(t) || isArray(t) || t == errorFlag || t == zoneType {
		return nil
	}
	if isSequence(e.Type) {
		for root := sliceRoot(e); e != root; e = e.Args[0] {
			if isList(e.Type) {
				if err := o.hold(e.Args[1], held); err != nil {
					return err
				}
			}
		}
		held[checkKey(e)]++
		if isSlice(e.Type) && o.owned(e) {
			return nil // Its elements are numbers.
		}
	}
	for _, a := range e.Args {
		if err := o.hold(a, held); err != nil {
			return err
		}
	}
	return nil
}
