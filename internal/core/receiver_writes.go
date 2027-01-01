package core

import (
	"fmt"
	"go/token"
	"reflect"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// ReceiverStore records a direct field update in program order. Value is
// already resolved against the SSA snapshots in scope at the store.
type ReceiverStore struct {
	Field int
	Path  []int `json:",omitempty"` // Further field indices, in declaration order from the root.
	Value *Expr
	Call  bool `json:",omitempty"` // Value replaces the whole receiver: a writing method called on it left this state.
	// Local numbers the variable whose struct changes, from 1. Path is then the
	// whole path. The first entry for a variable is its zero value, and calls of
	// methods that only read are logged too. Zero means the receiver.
	Local int `json:"local,omitempty"`
}

// A chain of FieldAddr instructions contains the compiler-resolved indices,
// including every embedded field in a promoted selector. Never follow an
// intervening load, conversion, phi or call.
func addressPath(addr ssa.Value) (ssa.Value, []int) {
	var path []int
	for {
		a, ok := addr.(*ssa.FieldAddr)
		if !ok {
			break
		}
		path = append(path, a.Field)
		addr = a.X
	}
	if wrapped(addr) != nil {
		path = append(path, 0)
	}
	slices.Reverse(path)
	return addr, path
}

func receiverPath(addr, recv ssa.Value) []int {
	root, path := addressPath(addr)
	if root != recv {
		return nil
	}
	return path
}

func writesReceiver(f *ssa.Function) bool {
	return len(receiverWrites(f, map[*ssa.Function]bool{})) != 0
}

// receiverWrites returns the path of each receiver field that f, or a method it
// calls on the same receiver, stores to. It also recognizes stores to an element
// of an array or slice field. Lowering accepts only the array.
func receiverWrites(f *ssa.Function, seen map[*ssa.Function]bool) [][]int {
	if seen[f] || len(f.Params) == 0 {
		return nil // Lowering rejects recursion.
	}
	seen[f] = true
	if f.Pkg != nil {
		buildBody(f)
	}
	var paths [][]int
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			if c, ok := inst.(*ssa.Call); ok {
				if callee, ok := receiverCall(c, f.Params[0]); ok {
					paths = append(paths, receiverWrites(callee, seen)...)
				}
			}
			if m := writtenMap(inst); m != nil {
				if addr := fieldOfMap(m); addr != nil {
					if path := receiverPath(addr, f.Params[0]); len(path) != 0 {
						paths = append(paths, path)
					}
				}
			}
			v, ok := inst.(*ssa.Store)
			if !ok {
				continue
			}
			addr := v.Addr
			if element := storedElement(v); element != nil {
				addr = element.X
				if load, ok := addr.(*ssa.UnOp); ok && load.Op == token.MUL {
					addr = load.X
				}
			}
			if path := receiverPath(addr, f.Params[0]); len(path) != 0 {
				paths = append(paths, path)
			}
		}
	}
	return paths
}

// Check every use of each intermediate address before erasing pointers.
func (l *lowering) checkReceiverWrites() error {
	recv := l.f.Params[0]
	l.receiverStores = receiverWrites(l.f, map[*ssa.Function]bool{})
	for _, ref := range *recv.Referrers() {
		switch v := ref.(type) {
		case *ssa.FieldAddr:
			if !localAccesses(v, true) {
				return l.fail(v, "unsupported receiver field address use").because(errBorrow)
			}
		case *ssa.UnOp:
			if v.Op != token.MUL {
				return l.fail(v, "unsupported writable receiver use")
			}
		case *ssa.Store:
			if v.Addr != recv || wrapped(recv) == nil {
				return l.fail(v, "unsupported writable receiver use")
			}
		case *ssa.Call:
			if _, ok := receiverCall(v, recv); !ok {
				return l.fail(v, "receiver passed to something other than its own method")
			}
		case *ssa.Return:
			if !l.p.ReturnsReceiver {
				return l.resultError(l.f.Signature.Results().At(slices.Index(v.Results, ssa.Value(recv))), "which may not be the receiver on every path, or has another result beside it")
			}
		default:
			if nilTest(ref, recv) && !l.nilable {
				continue
			}
			return l.fail(ref, "unsupported writable receiver use")
		}
	}
	if c := unorderedWrite(l.f, recv, func(c *ssa.Call) [][]int {
		if callee, ok := receiverCall(c, recv); ok {
			return receiverWrites(callee, map[*ssa.Function]bool{})
		}
		return nil
	}); c != nil {
		return l.fail(c, unorderedRead).because(errHandover)
	}
	return nil
}

// Keep the historical one-segment encoding for existing setters. A
// non-scalar parameter in that encoding must replace a field directly.
func (p *Program) encodeReceiverStores() {
	if p.genericLoop() {
		return
	}
	n := p.Entry
	if n.Kind == "return" && len(n.Checks) == 0 && len(p.Results) == 1 && (len(p.Inputs) == 1 || len(p.Inputs) == 2 && !isCollection(p.Inputs[1])) {
		legacy := len(p.Inputs) == 1 || scalarType(p.Inputs[1])
		for _, store := range n.ReceiverStores {
			if _, record := p.Records[store.Value.Type]; record && store.Value.Op != "arg" {
				legacy = false
				break
			}
			if store.Value.Op == "arg" && store.Value.ID == 1 {
				legacy = true
			}
		}
		if legacy {
			p.ReceiverStores, n.ReceiverStores = n.ReceiverStores, nil
			return
		}
	}
	p.Version = wireVersion(branchStores)
}

// Reconstruct every exit independently of the snapshots used by the evaluator
// and both Lean translations. b.node has already checked the control tree,
// result arities and expression types, except for the stores themselves.
func (b *bodyValidator) validateReceiverWrites() error {
	p := b.p
	values, id := p.ValueResults()
	if len(p.Inputs) == 0 || id != p.Inputs[0] {
		return fmt.Errorf("invalid writable receiver boundary")
	}
	if err := validateSnapshot(p, b.details, "writable"); err != nil {
		return err
	}
	for i, types := range [][]string{p.Inputs[1:], values} {
		for _, t := range types {
			if !receiverLeaf(t) && !isMap(t) && !b.details[t].receiver && (i == 0 || t != errorFlag) && !b.p.Records[t].Variant {
				return fmt.Errorf("invalid writable receiver value type %q", t)
			}
		}
	}
	if p.programStores() && (len(p.Inputs) > 2 || len(values) != 0 || p.Entry.Kind != "return" || len(p.Entry.Checks) != 0) {
		return fmt.Errorf("invalid straight-line receiver boundary")
	}

	r := receiverReplay{bodyValidator: b, fields: p.Records[id].Fields, checkedExpressions: make(checkedExpressions)}
	b.inStep = false
	if err := r.walk(p.Entry, &Expr{Op: "arg", Type: id}, 0); err != nil {
		return err
	}
	if p.Step != nil {
		// Each visit starts from the state that the previous one left.
		b.inStep = true
		r.checkedExpressions = make(checkedExpressions)
		if err := r.walk(p.Step, &Expr{Op: "slot", Type: id, ID: len(p.Slots) - 1}, 0); err != nil {
			return fmt.Errorf("step: %w", err)
		}
	}
	if !r.stored {
		return fmt.Errorf("missing receiver stores")
	}
	return nil
}

// A failed check, such as a bounds check or a division by zero, makes the whole
// result a panic, so the model never shows a caller the writes that came before it.
func receiverCheck(e *Expr) bool {
	switch operationCheck(e) {
	case checkRead, checkSubstring, checkCall, checkTruncate, checkDivisor, checkInt, checkShift:
		return true
	case checkWrite:
		return isArray(e.Type) || e.Op == "put"
	}
	return buildsSlice(e) // checkOwnedSlices decides whether it is allowed.
}

// sharedArray reports whether a store of type t could change what one of the
// slices in an input contains. A slice can share memory with an array in the
// same receiver, as after s.buf = s.arr[:], but the snapshot copies both.
// Element types have the same name whenever Go allows such a slice.
func (p *Program) sharedArray(t string) bool {
	return p.holds(t, func(array string) bool {
		c, _ := collectionType(array)
		return c.length > 0 && slices.ContainsFunc(p.Inputs, func(input string) bool {
			return p.holds(input, func(slice string) bool { return slice == "[]"+c.elem })
		})
	})
}

// holds reports whether t or a field of t at any depth satisfies match, also in
// the elements of a slice of structs.
func (p *Program) holds(t string, match func(string) bool) bool {
	if r, ok := p.Records[t]; ok {
		return slices.ContainsFunc(r.Fields, func(f Field) bool { return p.holds(f.Type, match) })
	}
	if match(t) {
		return true
	}
	elem, ok := listElem(t)
	if _, record := p.Records[elem]; !ok || !record {
		return false
	}
	return p.holds(elem, match)
}

type receiverReplay struct {
	*bodyValidator
	fields []Field
	checkedExpressions
	stored bool
}

func (r *receiverReplay) walk(n *Node, state *Expr, depth int) error {
	for _, e := range n.Checks {
		if !receiverCheck(e) || slices.ContainsFunc(e.Args, func(x *Expr) bool { return !r.available(x) }) {
			return fmt.Errorf("invalid receiver check")
		}
		defer r.record(e)()
	}

	stores := n.ReceiverStores
	if r.p.programStores() {
		stores = r.p.ReceiverStores
	}
	state, err := r.apply(state, stores, r.receiverCalls(n), depth)
	if err != nil {
		return err
	}
	switch n.Kind {
	case "branch":
		if !r.available(n.Cond) {
			return fmt.Errorf("unchecked receiver condition")
		}
		if err := r.walk(n.Yes, state, depth+1); err != nil {
			return err
		}
		return r.walk(n.No, state, depth+1)
	case "return", "next":
		last := len(n.Values) - 1
		for _, e := range n.Values[:last] {
			if !r.available(e) {
				return fmt.Errorf("unchecked receiver result")
			}
		}
		if !reflect.DeepEqual(state, n.Values[last]) {
			return fmt.Errorf("receiver stores disagree with final snapshot")
		}
		return nil
	case "panic":
		if r.p.World != 0 || r.p.hasHeldMaps() {
			return nil // A dependency or a map is nil. The report says that the final receiver is unknown.
		}
		fallthrough
	default:
		return refusal{fmt.Errorf("unsupported receiver terminator %q", n.Kind), errBorrow}
	}
}

// Replay has its own reconstruction, independent of the lowering snapshot.
// Rebuild one level at a time so untouched siblings retain the prior value.
func replayFields(state *Expr, fields []Field) *Expr {
	next := &Expr{Op: "struct", Type: state.Type, Args: make([]*Expr, len(fields))}
	if state.Op == "struct" {
		copy(next.Args, state.Args)
	} else {
		for i, f := range fields {
			next.Args[i] = &Expr{Op: "field", Type: f.Type, ID: i, Args: []*Expr{state}}
		}
	}
	return next
}

// receiverCalls lists the calls in n of methods on the receiver, in order.
func (r *receiverReplay) receiverCalls(n *Node) []*Expr {
	var calls []*Expr
	for _, e := range n.Checks {
		if e.Op == "call" && (r.p.callee(e.ID).ReadOnlyReceiver || r.p.callee(e.ID).WritableReceiver) {
			calls = append(calls, e)
		}
	}
	return calls
}

// Allocate a new vector only for segments with writes. Siblings may safely
// reuse the incoming snapshot, including argument zero on a no-write path.
//
// Every method called on the receiver must get the state at its place among
// the stores. The state a writing method leaves must be the next store.
func (r *receiverReplay) apply(state *Expr, stores []ReceiverStore, calls []*Expr, depth int) (*Expr, error) {
	if err := r.charge(len(r.fields)+len(stores), depth); err != nil {
		return nil, err
	}
	skipReads := func() {
		for len(calls) > 0 && r.p.callee(calls[0].ID).ReadOnlyReceiver && reflect.DeepEqual(calls[0].Args[0], state) {
			calls = calls[1:]
		}
	}
	skipReads()
	var next *Expr
	needsReplacement := r.p.programStores() && len(r.p.Inputs) == 2 && !scalarType(r.p.Inputs[1])
	for i, store := range stores {
		r.stored = true
		if store.Call {
			if len(calls) == 0 || store.Field != 0 || len(store.Path) != 0 || !r.callState(calls[0], state, store.Value) {
				return nil, fmt.Errorf("receiver store %d is not the state left by a call", i)
			}
			state, next, calls = store.Value, nil, calls[1:]
			skipReads()
			continue
		}
		if next == nil {
			next = replayFields(state, r.fields)
			state = next
		}
		if store.Field < 0 || store.Field >= len(r.fields) || r.fields[store.Field].Name == "_" {
			return nil, fmt.Errorf("invalid receiver store %d", i)
		}
		dest := &next.Args[store.Field]
		for j, index := range store.Path {
			parent := *dest
			fields := r.p.Records[parent.Type].Fields
			if index < 0 || index >= len(fields) || fields[index].Name == "_" {
				return nil, fmt.Errorf("invalid receiver store %d path", i)
			}
			if err := r.charge(len(fields), depth+j+1); err != nil {
				return nil, err
			}
			child := replayFields(parent, fields)
			*dest = child
			dest = &child.Args[index]
		}
		if err := r.expr(store.Value, (*dest).Type, depth+1); err != nil {
			return nil, fmt.Errorf("receiver store %d: %w", i, err)
		}
		if !r.available(store.Value) {
			return nil, fmt.Errorf("unchecked receiver store %d", i)
		}
		if r.p.sharedArray(store.Value.Type) {
			return nil, fmt.Errorf("receiver store %d changes an array that a slice may share", i)
		}
		if _, nested := r.p.Records[store.Value.Type]; nested && r.p.programStores() {
			if store.Value.Op != "arg" || store.Value.ID == 0 {
				return nil, fmt.Errorf("expected direct record argument in store %d", i)
			}
			needsReplacement = false
		}
		*dest = store.Value
		skipReads()
	}
	if len(calls) != 0 {
		return nil, fmt.Errorf("method called with another receiver state, or its writes were lost")
	}
	if needsReplacement {
		return nil, fmt.Errorf("missing receiver replacement")
	}
	return state, nil
}

// callState reports whether result is the receiver left by the call e of a
// writing method on state. No array it writes may share memory with a slice.
func (r *receiverReplay) callState(e, state, result *Expr) bool {
	q := r.p.callee(e.ID)
	if !q.WritableReceiver || !reflect.DeepEqual(e.Args[0], state) || r.p.sharesStores(q) {
		return false
	}
	last := len(q.Results) - 1
	if last == 0 {
		return reflect.DeepEqual(result, e)
	}
	return result != nil && result.Op == "extract" && result.ID == last && result.Type == q.Results[last] && len(result.Args) == 1 && reflect.DeepEqual(result.Args[0], e)
}

// sharesStores reports whether q, or a method it calls, stores an array that a
// slice in the inputs of p may share.
func (p *Program) sharesStores(q *Program) bool {
	shares := func(stores []ReceiverStore) bool {
		return slices.ContainsFunc(stores, func(s ReceiverStore) bool { return !s.Call && p.sharedArray(s.Value.Type) })
	}
	var visit func(*Node) bool
	visit = func(n *Node) bool {
		return n != nil && (shares(n.ReceiverStores) || visit(n.Yes) || visit(n.No))
	}
	return shares(q.ReceiverStores) || visit(q.Entry) || visit(q.Step) || slices.ContainsFunc(q.Callees, p.sharesStores)
}
