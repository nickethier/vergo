package core

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"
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
// decides what happens to its fields.
func pointerReceiver(recv types.Type) (*types.Named, error) {
	ptr, ok := types.Unalias(recv).(*types.Pointer)
	if !ok {
		return nil, fmt.Errorf("expected a declared pointer receiver on a named struct")
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || !packageType(named) {
		return nil, fmt.Errorf("expected a declared pointer receiver on a non-generic named struct")
	}
	if _, ok := named.Underlying().(*types.Struct); !ok {
		return nil, fmt.Errorf("expected a struct receiver")
	}
	return named, nil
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
	if !ok || !found || record.Name != name || !token.IsIdentifier(method) || p.Package == "" || id != "record:"+p.Package+"."+name {
		return fmt.Errorf("invalid %s receiver identity", kind)
	}
	if !details[id].receiver {
		return fmt.Errorf("receiver requires named records with scalar or collection leaves, got %q", id)
	}
	return nil
}
