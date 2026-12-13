package core

import (
	"fmt"
	"go/token"
	"go/types"
	"reflect"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// ReceiverStore records a direct field update in program order. Value is
// already resolved against the SSA snapshots in scope at the store.
type ReceiverStore struct {
	Field int
	Value *Expr
}

func writableMethodSignature(sig *types.Signature) (*types.Named, error) {
	if sig.Recv() == nil || sig.Results().Len() != 0 || sig.Params().Len() > 1 {
		return nil, fmt.Errorf("writable receiver requires at most one value argument and no results")
	}
	named, err := snapshotReceiver(sig.Recv().Type())
	if err != nil {
		return nil, err
	}
	if sig.Params().Len() == 1 {
		arg := sig.Params().At(0).Type()
		if readOnlyScalar(arg) == "" {
			for f := range named.Underlying().(*types.Struct).Fields() {
				if f.Name() != "_" && types.Identical(f.Type(), arg) {
					return named, nil
				}
			}
			return nil, fmt.Errorf("expected a scalar or the exact value type of a receiver field")
		}
	}
	return named, nil
}

// Check all uses before allowing the parameter to act as local record storage.
// In particular, a call cannot retain an alias to the caller's memory.
func (l *lowering) checkReceiverWrites() error {
	recv := l.f.Params[0]
	entry := l.f.Blocks[0].Instrs
	if len(l.f.Blocks) != 1 {
		return l.fail(entry[len(entry)-1], "writable receiver requires straight-line control")
	}
	stored := false
	var replacement *ssa.Parameter
	if len(l.f.Params) == 2 && readOnlyScalar(l.f.Params[1].Type()) == "" {
		replacement = l.f.Params[1]
	}
	replaced := false
	for _, inst := range entry {
		switch v := inst.(type) {
		case *ssa.FieldAddr:
			if v.X == recv {
				continue
			}
		case *ssa.Store:
			if a, ok := v.Addr.(*ssa.FieldAddr); ok && a.X == recv {
				if readOnlyScalar(v.Val.Type()) == "" {
					if replacement == nil || v.Val != replacement {
						return l.fail(v, "expected a direct record argument store")
					}
					replaced = true
				}
				stored = true
				continue
			}
		case *ssa.UnOp:
			if a, ok := v.X.(*ssa.FieldAddr); ok && a.X == recv && v.Op == token.MUL {
				continue
			}
		case *ssa.BinOp:
			if scalarOperands(v) && (v.Op == token.ADD || v.Op == token.SUB || v.Op == token.AND || v.Op == token.OR || v.Op == token.XOR) {
				continue
			}
		case *ssa.ChangeType:
			if scalarOperands(v) {
				continue
			}
		case *ssa.Return:
			if replacement != nil && !replaced {
				return l.fail(v, "record argument must replace a receiver field")
			}
			if !stored {
				return l.fail(v, "writable receiver requires a direct field store")
			}
			continue
		}
		return l.fail(inst, "unsupported operation on writable receiver")
	}
	return nil
}

// Reconstruct the final fields independently from the ordered store log.
// Existing record evaluation and both Lean translations consume that snapshot.
func (b *bodyValidator) validateReceiverWrites() error {
	p := b.p
	if p.ReadOnlyReceiver || p.Writable || p.Recursive || p.Step != nil || len(p.Callees) != 0 || len(p.Slots) != 0 ||
		len(p.Inputs) < 1 || len(p.Inputs) > 2 ||
		len(p.Results) != 1 || p.Results[0] != p.Inputs[0] || p.Entry.Kind != "return" || len(p.Entry.Checks) != 0 {
		return fmt.Errorf("invalid writable receiver boundary")
	}
	id := p.Inputs[0]
	record, ok := p.Records[id]
	name, method, found := strings.Cut(p.Function, ".")
	if !ok || !found || record.Name != name || !token.IsIdentifier(method) || p.Package == "" || id != "record:"+p.Package+"."+name {
		return fmt.Errorf("invalid writable receiver identity")
	}
	if err := validateSnapshotFields(p, id); err != nil {
		return err
	}
	// A non-scalar argument must be consumed in a direct whole-field
	// store. The expression validator checks its exact named type.
	needsReplacement := len(p.Inputs) == 2 && p.Inputs[1] != "bool" && !number(p.Inputs[1])
	initial := &Expr{Op: "arg", Type: id}
	final := &Expr{Op: "struct", Type: id}
	for i, f := range record.Fields {
		final.Args = append(final.Args, &Expr{Op: "field", Type: f.Type, ID: i, Args: []*Expr{initial}})
	}
	for i, store := range p.ReceiverStores {
		if store.Field < 0 || store.Field >= len(record.Fields) || record.Fields[store.Field].Name == "_" {
			return fmt.Errorf("invalid receiver store %d", i)
		}
		if err := b.expr(store.Value, record.Fields[store.Field].Type, 1); err != nil {
			return fmt.Errorf("receiver store %d: %w", i, err)
		}
		if _, nested := p.Records[store.Value.Type]; nested {
			if store.Value.Op != "arg" || store.Value.ID != 1 {
				return fmt.Errorf("expected direct record argument in store %d", i)
			}
			needsReplacement = false
		}
		final.Args[store.Field] = store.Value
	}
	if needsReplacement {
		return fmt.Errorf("missing receiver replacement")
	}
	if !reflect.DeepEqual(final, p.Entry.Values[0]) {
		return fmt.Errorf("receiver stores disagree with final snapshot")
	}
	return nil
}
