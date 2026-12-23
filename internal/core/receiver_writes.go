package core

import (
	"fmt"
	"go/token"
	"go/types"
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
}

func snapshotMethodSignature(sig *types.Signature) (*types.Named, error) {
	if sig.Recv() == nil {
		return nil, fmt.Errorf("expected a pointer receiver")
	}
	named, err := pointerReceiver(sig.Recv().Type())
	if err != nil {
		return nil, err
	}
	for _, tuple := range []*types.Tuple{sig.Params(), sig.Results()} {
		for v := range tuple.Variables() {
			if t := primitive(types.Default(types.Unalias(v.Type()))); !receiverValue(t) {
				if _, err := namedSnapshot(types.NewPointer(v.Type()), snapshotOperand); err != nil {
					return nil, fmt.Errorf("expected a scalar, string, array or named snapshot value, got %s", v.Type())
				}
			}
		}
	}
	return named, nil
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

// writesReceiver also recognizes stores to an element of an array or slice
// field. Lowering accepts only the array.
func writesReceiver(f *ssa.Function) bool {
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			v, ok := inst.(*ssa.Store)
			if !ok {
				continue
			}
			addr := v.Addr
			if element, ok := addr.(*ssa.IndexAddr); ok {
				addr = element.X
				if load, ok := addr.(*ssa.UnOp); ok && load.Op == token.MUL {
					addr = load.X
				}
			}
			if len(receiverPath(addr, f.Params[0])) != 0 {
				return true
			}
		}
	}
	return false
}

// Check every use of each intermediate address before erasing pointers.
func (l *lowering) checkReceiverWrites() error {
	recv := l.f.Params[0]
	for _, ref := range *recv.Referrers() {
		switch v := ref.(type) {
		case *ssa.FieldAddr:
			if !localAccesses(v, true) {
				return l.fail(v, "unsupported receiver field address use")
			}
		case *ssa.UnOp:
			if v.Op != token.MUL {
				return l.fail(v, "unsupported writable receiver use")
			}
		default:
			return l.fail(ref, "unsupported writable receiver use")
		}
	}
	return nil
}

// Keep the historical one-segment encoding for existing setters. A
// non-scalar parameter in that encoding must replace a field directly.
func (p *Program) encodeReceiverStores() {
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
	for _, types := range [][]string{p.Inputs[1:], values} {
		for _, t := range types {
			if !receiverValue(t) && !b.details[t].receiver {
				return fmt.Errorf("invalid writable receiver value type %q", t)
			}
		}
	}
	if p.programStores() && (len(p.Inputs) > 2 || len(values) != 0 || p.Entry.Kind != "return" || len(p.Entry.Checks) != 0) {
		return fmt.Errorf("invalid straight-line receiver boundary")
	}

	r := receiverReplay{bodyValidator: b, fields: p.Records[id].Fields, checkedExpressions: make(checkedExpressions)}
	if err := r.walk(p.Entry, &Expr{Op: "arg", Type: id}, 0); err != nil {
		return err
	}
	if !r.stored {
		return fmt.Errorf("missing receiver stores")
	}
	return nil
}

// A failed bounds check makes the whole result a panic, so the model never
// shows a caller the writes that came before it.
func receiverCheck(e *Expr) bool {
	switch operationCheck(e) {
	case checkRead, checkSubstring:
		return true
	case checkWrite:
		return isArray(e.Type)
	}
	return checkedArithmetic(e) && !divisionCheck(e)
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

// holds reports whether t or a field of t at any depth satisfies match.
func (p *Program) holds(t string, match func(string) bool) bool {
	if r, ok := p.Records[t]; ok {
		return slices.ContainsFunc(r.Fields, func(f Field) bool { return p.holds(f.Type, match) })
	}
	return match(t)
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
	if len(stores) > 0 {
		var err error
		state, err = r.apply(state, stores, depth)
		if err != nil {
			return err
		}
		r.stored = true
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
	case "return":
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
	default:
		return fmt.Errorf("unsupported receiver terminator %q", n.Kind)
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

// Allocate a new vector only for segments with writes. Siblings may safely
// reuse the incoming snapshot, including argument zero on a no-write path.
func (r *receiverReplay) apply(state *Expr, stores []ReceiverStore, depth int) (*Expr, error) {
	if err := r.charge(len(r.fields)+len(stores), depth); err != nil {
		return nil, err
	}
	next := replayFields(state, r.fields)
	needsReplacement := r.p.programStores() && len(r.p.Inputs) == 2 && !scalarType(r.p.Inputs[1])
	for i, store := range stores {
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
		if r.details[store.Value.Type].partial {
			return nil, fmt.Errorf("receiver store %d has fields that are not modeled", i)
		}
		if _, nested := r.p.Records[store.Value.Type]; nested && r.p.programStores() {
			if store.Value.Op != "arg" || store.Value.ID == 0 {
				return nil, fmt.Errorf("expected direct record argument in store %d", i)
			}
			needsReplacement = false
		}
		*dest = store.Value
	}
	if needsReplacement {
		return nil, fmt.Errorf("missing receiver replacement")
	}
	return next, nil
}
