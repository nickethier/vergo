package structured

import (
	"strconv"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
)

// ReceiverFrames compares the validated core write log with every returned
// snapshot of a flat int64 receiver. The receiver must be a fresh non-nil
// allocation in the caller. The inputs are its fields followed by the
// scalar parameters. This checks the modeled mutation only. Callers must
// separately review erased behavior (e.g. the shop's error construction),
// binding to source, and the caller's allocation and return properties.
func ReceiverFrames(p *core.Program, frame []string) ([]logic.Located, error) {
	if p == nil {
		return nil, ErrUnsupported
	}
	if err := core.Validate(p); err != nil {
		return nil, err
	}
	if !p.WritableReceiver || p.Step != nil || len(p.Blocks)+len(p.Callees)+len(p.ReceiverStores)+len(p.Unknown) != 0 ||
		len(p.Results) != 2 || p.Results[0] != "error.nonNil" || p.Results[1] != p.Inputs[0] {
		return nil, ErrUnsupported
	}
	rec := p.Records[p.Inputs[0]]
	if len(rec.Fields) == 0 || len(rec.Skipped) != 0 || rec.Pointer || rec.Variant {
		return nil, ErrUnsupported
	}
	var before Object
	s := logic.Spec{Width: uint8(p.Bits)}
	for _, f := range rec.Fields {
		if f.Type != "int64" {
			return nil, ErrUnsupported
		}
		before.Fields = append(before.Fields, f.Name)
		before.Values = append(before.Values, uint32(len(s.Inputs)))
		s.Inputs = append(s.Inputs, logic.I64)
	}
	for _, typ := range p.Inputs[1:] {
		if typ != "int64" {
			return nil, ErrUnsupported
		}
		s.Inputs = append(s.Inputs, logic.I64)
	}
	for i, typ := range s.Inputs {
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Arg, Sort: typ, Value: uint64(i)})
	}
	var allowed []Place
	for _, name := range frame {
		allowed = append(allowed, Field(1, name))
	}
	// Keep all generated node indices in one DAG. Each output obligation
	// retains only its own dominating branch assumptions.
	add := func(n logic.Node) uint32 {
		s.Nodes = append(s.Nodes, n)
		return uint32(len(s.Nodes) - 1)
	}
	var scalar func(*core.Expr) (uint32, error)
	scalar = func(e *core.Expr) (uint32, error) {
		switch e.Op {
		case "arg":
			if e.ID > 0 {
				return uint32(len(before.Fields) + e.ID - 1), nil
			}
		case "field":
			if e.Args[0].Op == "arg" && e.Args[0].ID == 0 {
				return before.Values[e.ID], nil
			}
		case "const":
			if e.Type == "int64" {
				n, err := strconv.ParseInt(e.Value, 10, 64)
				if err != nil {
					return 0, err
				}
				return add(logic.Node{Op: logic.Const, Sort: logic.I64, Value: uint64(n)}), nil
			}
		case "+", "-", "<", "<=", ">", ">=", "==":
			l, err := scalar(e.Args[0])
			if err != nil {
				return 0, err
			}
			r, err := scalar(e.Args[1])
			if err != nil {
				return 0, err
			}
			op := map[string]logic.Op{"+": logic.Add, "-": logic.Sub, "<": logic.Lt, "<=": logic.Le, ">": logic.Lt, ">=": logic.Le, "==": logic.Eq}[e.Op]
			if e.Op == ">" || e.Op == ">=" {
				l, r = r, l
			}
			typ := logic.Bool
			if op == logic.Add || op == logic.Sub {
				typ = logic.I64
			}
			return add(logic.Node{Op: op, Sort: typ, Args: []uint32{l, r}}), nil
		}
		return 0, ErrUnsupported
	}
	var out []logic.Located
	budget := 1 << 20
	var walk func(*core.Node, string, []uint32) error
	walk = func(n *core.Node, path string, hyps []uint32) error {
		if len(n.Checks) > 0 {
			return ErrUnsupported
		}
		if n.Kind == "branch" && len(n.ReceiverStores) == 0 {
			cond, err := scalar(n.Cond)
			if err != nil {
				return err
			}
			if err = walk(n.Yes, path+".yes", append(hyps, cond)); err != nil {
				return err
			}
			neg := add(logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{cond}})
			return walk(n.No, path+".no", append(hyps, neg))
		}
		if n.Kind != "return" {
			return ErrUnsupported
		}
		var writes []Write
		for _, w := range n.ReceiverStores {
			if w.Local != 0 || w.Call || len(w.Path) != 0 {
				return ErrUnsupported
			}
			val, err := scalar(w.Value)
			if err != nil {
				return err
			}
			writes = append(writes, Write{Field(1, before.Fields[w.Field]), val})
		}
		after := before
		snapshot := n.Values[1]
		switch {
		case snapshot.Op == "arg" && snapshot.ID == 0:
		case snapshot.Op == "struct":
			after.Values = nil
			for _, field := range snapshot.Args {
				id, err := scalar(field)
				if err != nil {
					return err
				}
				after.Values = append(after.Values, id)
			}
		default:
			return ErrUnsupported
		}
		cost := len(s.Nodes) + len(s.Inputs) + len(hyps) + len(allowed) + len(writes) + 1
		if cost > budget/len(before.Fields) {
			return logic.ErrLimit
		}
		budget -= cost * len(before.Fields)
		transition := Transition{Before: Heap{before}, After: Heap{after}, Frame: allowed, Writes: writes}
		s.Assumptions = hyps
		checks, err := transition.Obligations(logic.Origin{Program: p.Package + "." + p.Function, Site: path}, s)
		if err != nil {
			return err
		}
		out = append(out, checks...)
		return nil
	}
	if err := walk(p.Entry, "entry", nil); err != nil {
		return nil, err
	}
	if _, err := logic.NewClosure(out); err != nil {
		return nil, err
	}
	return out, nil
}
