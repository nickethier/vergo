package core

import (
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A reader receives the snapshot live at the call site. It can neither
// observe an address nor retain it. Aliases resolve before crossing the
// call boundary, even when a prior store replaced the original argument.
func (l *lowering) snapshotCall(env bindings, c *ssa.Call, f *ssa.Function, states [2]*Expr) (*Expr, error) {
	a := c.Call.Args[0]
	obj, ok := l.object(a)
	if !ok || f.Pkg == nil || f.Synthetic != "" || f.Signature.Variadic() || f.Signature.TypeParams().Len() != 0 {
		return nil, l.fail(c, "expected a direct snapshot reader")
	}
	t := l.p.Inputs[2]
	var x *Expr
	var elem string
	if l.p.HasMaps() {
		elem = mapBoundary(f.Signature).mapElem
		if elem == "" || mapRecordKey(elem) != t {
			return nil, l.fail(c, "incompatible map reader")
		}
		if obj == absent {
			x = l.zeroRecord(t)
		} else {
			x = states[obj]
		}
	} else {
		named, err := snapshotReceiver(a.Type())
		if err != nil || l.typ(named) != t || obj == absent {
			return nil, l.fail(c, "expected a non-nil pointer reader argument")
		}
		x = env[l.f.Params[obj]]
	}
	e := &Expr{Op: "call", Type: l.typ(c.Type()), Args: []*Expr{x}}
	for _, a := range c.Call.Args[1:] {
		arg := l.value(env, a)
		if arg == nil || !scalarType(arg.Type) {
			return nil, l.fail(c, "expected scalar reader argument")
		}
		e.Args = append(e.Args, arg)
	}
	id, ok := l.callees[f]
	if !ok {
		q, err := l.lowerReader(c, f, t, elem, e.Type)
		if err != nil {
			return nil, err
		}
		id = len(l.p.Callees)
		l.callees[f] = id
		l.p.Callees = append(l.p.Callees, q)
	}
	e.ID = id
	return e, nil
}

// Use the ordinary value ABI. Only direct loads of the first parameter
// are allowed, so nil maps can use an empty snapshot and the reader
// cannot distinguish a copy from the original storage.
func (l *lowering) lowerReader(c *ssa.Call, f *ssa.Function, t, elem, result string) (*Program, error) {
	f.Pkg.Build()
	if len(f.Blocks) == 0 || l.graph.active[f] {
		return nil, l.fail(c, "missing or recursive snapshot reader")
	}
	q := &Program{Version: wireVersion(valueIR), Bits: l.bits, Package: f.Pkg.Pkg.Path(), Function: f.Name(), Records: l.p.Records, Inputs: []string{t}, Results: []string{result}}
	r := lowering{graph: l.graph, f: f, p: q, active: map[*ssa.BasicBlock]bool{}, seen: map[*ssa.BasicBlock]bool{}, objects: partition{0, absent}}
	r.initLocations()
	root := f.Params[0]
	arg := &Expr{Op: "arg", Type: t}
	env := bindings{}
	for i, a := range f.Params[1:] {
		typ := r.typ(a.Type())
		q.Inputs = append(q.Inputs, typ)
		env[a] = &Expr{Op: "arg", Type: typ, ID: i + 1}
	}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.FieldAddr:
				if elem == "" && v.X == root {
					continue
				}
			case *ssa.UnOp:
				if addr, ok := v.X.(*ssa.FieldAddr); ok && addr.X == root && scalarType(r.typ(v.Type())) {
					continue
				}
				if scalarOperands(inst) {
					continue
				}
			case *ssa.Lookup:
				if elem != "" && v.X == root {
					continue
				}
			case *ssa.Extract:
				if _, ok := v.Tuple.(*ssa.Lookup); ok {
					continue
				}
			case *ssa.BinOp, *ssa.Phi, *ssa.If, *ssa.Return, *ssa.Jump, *ssa.Convert, *ssa.ChangeType:
				if scalarOperands(inst) {
					continue
				}
			}
			return nil, r.fail(inst, "unsupported use in read-only snapshot helper")
		}
	}
	var err error
	if elem == "" {
		r.readOnly = root
		env[root] = arg
		q.Entry, err = r.walk(nil, f.Blocks[0], env, nil)
	} else {
		s := mapPath{env: env, elem: elem, states: [2]*Expr{arg}, presence: map[ssa.Value]*Expr{}, known: map[*Expr]bool{}}
		q.Entry, err = r.mapBlock(nil, f.Blocks[0], s, new(expansionWork))
	}
	return q, err
}

func (p *Program) allowsHelper(q *Program) bool {
	s := summarizeEffects(q)
	if s.totalScalarHelper() || p.FailureState && !p.genericLoop() && s.SingleScalar {
		return true
	}
	if (s.MayPanic && !q.writerFault()) || s.MayExhaust || s.WritesMemory || s.Allocates {
		return false
	}
	if len(q.Results) == 2 {
		return p.HasMemoryPair() && !p.HasMaps() && len(p.Inputs) >= 4 && q.capabilities() == valueIR &&
			len(q.Callees) == 0 && len(q.TypeArgs) == 0 && len(q.Inputs) >= 2 && (q.Entry.Kind == "return" || q.writerFault() && p.FailureState) &&
			slices.Equal(q.Inputs[:2], p.Inputs[2:4]) && scalarTypes(q.Inputs[2:]) && slices.Equal(q.Results, p.Inputs[2:4])
	}
	if q.capabilities() != valueIR || len(q.Results) != 1 || !scalarType(q.Results[0]) || len(q.Inputs) == 0 || !scalarTypes(q.Inputs[1:]) || len(q.Callees) != 0 {
		return false
	}
	t := q.Inputs[0]
	if p.HasMemoryPair() {
		return len(p.Inputs) >= 4 && t == p.Inputs[2]
	}
	return p.genericLoop() && s.Parameters[0] == stableBorrow && slices.Contains(p.Inputs, t)
}
