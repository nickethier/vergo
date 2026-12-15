package core

import (
	"encoding/json"
	"fmt"
	"go/token"
	"go/types"
	"reflect"

	"golang.org/x/tools/go/ssa"
)

// ReceiverStore records a direct field update in program order. Value is
// already resolved against the SSA snapshots in scope at the store.
type ReceiverStore struct {
	Field int
	Value *Expr
}

func snapshotMethodSignature(sig *types.Signature) (*types.Named, error) {
	if sig.Recv() == nil {
		return nil, fmt.Errorf("expected a pointer receiver")
	}
	named, err := snapshotReceiver(sig.Recv().Type())
	if err != nil {
		return nil, err
	}
	for _, tuple := range []*types.Tuple{sig.Params(), sig.Results()} {
		for v := range tuple.Variables() {
			if !isReceiverScalar(v.Type()) {
				if _, err := snapshotReceiver(types.NewPointer(v.Type())); err != nil {
					return nil, fmt.Errorf("expected scalar or named snapshot value, got %s", v.Type())
				}
			}
		}
	}
	return named, nil
}

// Only direct stores through the receiver select the writer boundary.
// Address uses that obscure ownership fail the subsequent use checks in
// either boundary. Stores to local copies do not select this boundary.
func writesReceiver(f *ssa.Function) bool {
	for _, ref := range *f.Params[0].Referrers() {
		if field, ok := ref.(*ssa.FieldAddr); ok {
			for _, use := range *field.Referrers() {
				if store, ok := use.(*ssa.Store); ok && store.Addr == field {
					return true
				}
			}
		}
	}
	return false
}

// Check all pointer uses before erasing addresses. Ordinary value operations
// and nonescaping local record copies still go through the shared walker.
func (l *lowering) checkReceiverWrites() error {
	recv := l.f.Params[0]
	for _, ref := range *recv.Referrers() {
		switch v := ref.(type) {
		case *ssa.FieldAddr:
			for _, use := range *v.Referrers() {
				switch x := use.(type) {
				case *ssa.Store:
					if x.Addr == v {
						if !isReceiverScalar(x.Val.Type()) {
							if _, ok := x.Val.(*ssa.Parameter); !ok {
								return l.fail(x, "expected a direct record argument store")
							}
						}
						continue
					}
				case *ssa.UnOp:
					if x.Op == token.MUL {
						continue
					}
				}
				return l.fail(use, "unsupported receiver field address use")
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
	if n.Kind == "return" && len(n.Checks) == 0 && len(p.Results) == 1 && len(p.Inputs) <= 2 {
		legacy := len(p.Inputs) == 1 || scalarType(p.Inputs[1])
		for _, store := range n.ReceiverStores {
			if store.Value.Op == "arg" && store.Value.ID == 1 {
				legacy = true
			}
		}
		if legacy {
			p.ReceiverStores, n.ReceiverStores = n.ReceiverStores, nil
			return
		}
	}
	p.Version = 2
}

// Reconstruct every exit independently of the snapshots used by the evaluator
// and both Lean translations. b.node has already checked the control tree,
// result arities and expression types, except for the stores themselves.
func (b *bodyValidator) validateReceiverWrites() error {
	p := b.p
	values, id := p.splitResults()
	if p.ReadOnlyReceiver || p.Writable || p.Recursive || p.Step != nil || len(p.Callees) != 0 ||
		len(p.Inputs) == 0 || id != p.Inputs[0] {
		return fmt.Errorf("invalid writable receiver boundary")
	}
	if err := validateSnapshot(p, b.details, "writable"); err != nil {
		return err
	}
	for _, types := range [][]string{p.Inputs[1:], values} {
		for _, t := range types {
			if !scalarType(t) && !b.details[t].snapshot {
				return fmt.Errorf("invalid writable receiver value type %q", t)
			}
		}
	}
	if p.Version == 1 && (len(p.Inputs) > 2 || len(values) != 0 || p.Entry.Kind != "return" || len(p.Entry.Checks) != 0) {
		return fmt.Errorf("invalid version 1 receiver boundary")
	}

	r := receiverReplay{bodyValidator: b, fields: p.Records[id].Fields, checked: make(map[string]int)}
	if err := r.walk(p.Entry, &Expr{Op: "arg", Type: id}, 0); err != nil {
		return err
	}
	if !r.stored {
		return fmt.Errorf("missing receiver stores")
	}
	return nil
}

type receiverReplay struct {
	*bodyValidator
	fields  []Field
	checked map[string]int
	stored  bool
}

// Arithmetic checks are the only checks in a receiver writer. Compare them
// structurally because a JSON round trip loses shared SSA expression pointers.
func receiverCheckKey(e *Expr) string {
	data, _ := json.Marshal(e) // Validated, bounded expressions contain only JSON primitives.
	return string(data)
}

func (r *receiverReplay) available(e *Expr) bool {
	if checkedArithmetic(e) {
		return r.checked[receiverCheckKey(e)] > 0
	}
	if signedShiftCheck(e) || e.Op == "read" || e.Op == "len" || e.Op == "call" || e.Op == "store" {
		return false
	}
	for _, a := range e.Args {
		if !r.available(a) {
			return false
		}
	}
	return true
}

func (r *receiverReplay) walk(n *Node, state *Expr, depth int) error {
	for _, e := range n.Checks {
		if !checkedArithmetic(e) || divisionCheck(e) || !r.available(e.Args[0]) || !r.available(e.Args[1]) {
			return fmt.Errorf("invalid receiver arithmetic check")
		}
		key := receiverCheckKey(e)
		r.checked[key]++
		defer func() { r.checked[key]-- }()
	}

	stores := n.ReceiverStores
	if r.p.Version == 1 {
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

// Allocate a new vector only for segments with writes. Siblings may safely
// reuse the incoming snapshot, including argument zero on a no-write path.
func (r *receiverReplay) apply(state *Expr, stores []ReceiverStore, depth int) (*Expr, error) {
	if err := r.charge(len(r.fields)+len(stores), depth); err != nil {
		return nil, err
	}
	next := &Expr{Op: "struct", Type: state.Type, Args: make([]*Expr, len(r.fields))}
	if state.Op == "arg" {
		for i, f := range r.fields {
			next.Args[i] = &Expr{Op: "field", Type: f.Type, ID: i, Args: []*Expr{state}}
		}
	} else {
		copy(next.Args, state.Args)
	}
	needsReplacement := r.p.Version == 1 && len(r.p.Inputs) == 2 && !scalarType(r.p.Inputs[1])
	for i, store := range stores {
		if store.Field < 0 || store.Field >= len(r.fields) || r.fields[store.Field].Name == "_" {
			return nil, fmt.Errorf("invalid receiver store %d", i)
		}
		if err := r.expr(store.Value, r.fields[store.Field].Type, depth+1); err != nil {
			return nil, fmt.Errorf("receiver store %d: %w", i, err)
		}
		if !r.available(store.Value) {
			return nil, fmt.Errorf("unchecked receiver store %d", i)
		}
		if _, nested := r.p.Records[store.Value.Type]; nested {
			if store.Value.Op != "arg" || store.Value.ID == 0 {
				return nil, fmt.Errorf("expected direct record argument in store %d", i)
			}
			needsReplacement = false
		}
		next.Args[store.Field] = store.Value
	}
	if needsReplacement {
		return nil, fmt.Errorf("missing receiver replacement")
	}
	return next, nil
}
