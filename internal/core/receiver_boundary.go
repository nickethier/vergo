package core

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// receiverLeaf reports whether a field of type t fits in a receiver snapshot.
// A slice is a copy of its elements, so a method that changes them is rejected.
func receiverLeaf(t string) bool { return scalarType(t) || isCollection(t) || isList(t) }

func isReceiverScalar(t types.Type) bool {
	if _, ok := t.Underlying().(*types.Basic); !ok {
		return false
	}
	return primitive(types.Default(types.Unalias(t))) != ""
}

// pointerReceiver checks only the shape of a method's receiver. A skipSet
// decides what happens to its fields. A type such as []string has none, and
// wrap decides whether it has a model.
func pointerReceiver(recv types.Type) (*types.Named, error) {
	ptr, ok := types.Unalias(recv).(*types.Pointer)
	if !ok {
		return nil, fmt.Errorf("expected a declared pointer receiver on a named struct")
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || !packageType(named) {
		return nil, fmt.Errorf("expected a declared pointer receiver on a non-generic named struct")
	}
	switch named.Underlying().(type) {
	case *types.Struct, *types.Basic, *types.Slice:
		return named, nil
	}
	return nil, fmt.Errorf("expected a struct, number, bool, string or slice receiver")
}

// wrapped returns the type that addr points to if its methods can change it and
// it is not a struct. Its model is a struct with the one field Value, so that
// the rules for receivers and for local structs apply to it unchanged.
func wrapped(addr ssa.Value) *types.Named {
	switch v := addr.(type) {
	case *ssa.Parameter:
		if f := v.Parent(); f.Signature.Recv() == nil || f.Params[0] != v {
			return nil
		}
	case *ssa.Alloc:
		if !callsOwnMethod(v) {
			return nil
		}
	default:
		return nil
	}
	named, err := pointerReceiver(addr.Type())
	if err != nil {
		return nil
	}
	if _, ok := named.Underlying().(*types.Struct); ok {
		return nil
	}
	return named
}

// modelOf returns the type of the model of what addr points to.
func (l *lowering) modelOf(addr ssa.Value) string {
	if named := wrapped(addr); named != nil {
		return l.wrap(named)
	}
	return l.typ(addr.Type().Underlying().(*types.Pointer).Elem())
}

// wrap returns the model of a variable of type t, for which wrapped holds.
func (l *lowering) wrap(t *types.Named) string {
	typ := l.argument(t)
	if typ == "" {
		return ""
	}
	key := recordKey(t)
	if l.p.Records == nil {
		l.p.Records = make(map[string]Record)
	}
	l.p.Records[key] = Record{Name: t.Obj().Name(), Fields: []Field{{"Value", typ}}}
	return key
}

// snapshotReceiver accepts a pointer to a struct whose fields all have a
// model. Values that can be compared, boxed or stored need it, because those
// uses observe every field. A hidden reference would make the snapshot depend
// on memory outside the struct.
func snapshotReceiver(recv types.Type) (*types.Named, error) {
	return namedSnapshot(recv, isReceiverScalar)
}

func namedSnapshot(recv types.Type, leaf func(types.Type) bool) (*types.Named, error) {
	named, err := pointerReceiver(recv)
	if err != nil {
		return nil, err
	}
	if _, ok := named.Underlying().(*types.Struct); !ok {
		return nil, fmt.Errorf("expected a struct")
	}
	seen := map[*types.Named]bool{}
	var visit func(*types.Named, int) error
	visit = func(n *types.Named, depth int) error {
		if depth > maxIRDepth {
			return fmt.Errorf("receiver exceeds depth limit")
		}
		if seen[n] {
			return nil
		}
		seen[n] = true
		for field := range n.Underlying().(*types.Struct).Fields() {
			if leaf(field.Type()) {
				continue
			}
			child, ok := types.Unalias(field.Type()).(*types.Named)
			if ok && packageType(child) {
				if _, ok := child.Underlying().(*types.Struct); ok {
					if err := visit(child, depth+1); err != nil {
						return fmt.Errorf("receiver field %s: %w", field.Name(), err)
					}
					continue
				}
			}
			return fmt.Errorf("receiver field %s has unsupported scalar type or record %s", field.Name(), field.Type())
		}
		return nil
	}
	if err := visit(named, 0); err != nil {
		return nil, err
	}
	return named, nil
}

// The SSA pass checks aliasing and non-escape before erasing addresses.
// Validate the invariants still observable in a serialized snapshot.
func validateReadOnlyReceiver(p *Program, details map[string]recordDetails) error {
	if p.Step != nil && !p.genericLoop() || p.Writable || p.Recursive || len(p.Inputs) == 0 {
		return fmt.Errorf("invalid read-only method boundary")
	}
	return validateSnapshot(p, details, "read-only")
}

// receiverPart reports whether e selects a field of a read-only receiver.
func (p *Program) receiverPart(e *Expr) bool {
	for e != nil && e.Op == "field" && len(e.Args) == 1 {
		e = e.Args[0]
	}
	return p.ReadOnlyReceiver && e != nil && e.Op == "arg" && e.ID == 0
}

// Both method shapes have already checked that input zero exists.
func validateSnapshot(p *Program, details map[string]recordDetails, kind string) error {
	id := p.Inputs[0]
	record, ok := p.Records[id]
	name, method, found := strings.Cut(p.Function, ".")
	if !found { // A function that borrows the struct can be in another package.
		name, method = record.Name, p.Function
	}
	if !ok || record.Name != name || !token.IsIdentifier(method) || p.Package == "" || found && recordBase(id) != "record:"+p.Package+"."+name {
		return fmt.Errorf("invalid %s receiver identity", kind)
	}
	if !details[id].receiver {
		return fmt.Errorf("receiver requires named records with scalar or collection leaves, got %q", id)
	}
	return nil
}
