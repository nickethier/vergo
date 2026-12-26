package core

import (
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A reader receives the snapshot live at the call site. It can neither
// observe an address nor retain it. Aliases resolve before crossing the
// call boundary, even when a prior store replaced the original argument.
func (l *lowering) snapshotCall(env bindings, c *ssa.Call, f *ssa.Function) (*Expr, error) {
	a := c.Call.Args[0]
	if f.Pkg == nil || f.Synthetic != "" || f.Signature.Variadic() || f.Signature.TypeParams().Len() != 0 {
		return nil, l.fail(c, "expected a direct snapshot reader")
	}
	t := l.store.elem
	var obj int
	var x *Expr
	var elem string
	if l.p.HasMaps() {
		var ok bool
		obj, ok = l.object(a)
		if !ok {
			return nil, l.fail(c, "expected a direct map reader")
		}
		elem = mapBoundary(f.Signature).mapElem
		if elem == "" || mapRecordKey(elem) != t {
			return nil, l.fail(c, "incompatible map reader")
		}
		if obj == absent {
			x = l.zeroRecord(t)
		}
	} else {
		named, err := snapshotReceiver(a.Type())
		ref := l.reference(env, a)
		if err != nil || l.typ(named) != t || ref == nil || ref.ID == absent {
			return nil, l.fail(c, "expected a non-nil pointer reader argument")
		}
		obj = ref.ID
	}
	if obj != absent {
		x = liveCell(l.store.cells[obj], t).load(env)
		if x == nil {
			return nil, l.fail(c, "unbound snapshot reader cell")
		}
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
	r := lowering{graph: l.graph, f: f, p: q, active: map[*ssa.BasicBlock]bool{}, seen: map[*ssa.BasicBlock]bool{}}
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
				if operandTypes(inst, isReceiverScalar) {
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
				if operandTypes(inst, isReceiverScalar) {
					continue
				}
			}
			return nil, r.fail(inst, "unsupported use in read-only snapshot helper")
		}
	}
	var err error
	env[root] = arg
	if elem == "" {
		r.readOnly = root
		q.Entry, err = r.walk(nil, f.Blocks[0], env, nil)
	} else {
		r.store = newSnapshotStore(f, 1, t)
		r.objects = []int{0}
		s := newMapPath(env, elem)
		q.Entry, err = r.mapBlock(nil, f.Blocks[0], s, new(expansionWork))
	}
	return q, err
}

func (p *Program) allowsHelper(q *Program) bool {
	s := summarizeEffects(q)
	if s.totalScalarHelper() || p.FailureState && !p.genericLoop() && s.SingleScalar {
		return true
	}
	if q.ReadOnlyReceiver || q.WritableReceiver {
		// Validate checks that the caller has the same receiver.
		if p.pointerCalls() && slices.ContainsFunc(slices.Concat(q.Inputs, q.Results), func(t string) bool { return isCollection(t) && t != "string" }) {
			return false
		}
		if p.pointerCalls() && p.FailureState && q.ReadOnlyReceiver {
			return !s.MayExhaust // The state before the call is the state it fails with.
		}
		if p.genericLoop() {
			// A panic ends the loop. No code of p runs after it, and the report
			// says that the model does not describe a receiver after a panic.
			return !s.MayExhaust
		}
		return p.pointerCalls() && !s.MayPanic && !s.MayExhaust
	}
	hasMap := func(t string) bool { return isMap(t) || q.holdsMap(t) }
	// With branchStores, q calls pointer methods on its own variables.
	if p.genericLoop() && !p.hasMemory() && !(s.MayPanic && (p.Writable || p.WritableReceiver)) && !s.MayExhaust && (!s.ReadsMemory || !p.Writable || slices.ContainsFunc(q.Inputs, hasMap)) && (q.capabilities() == valueIR || q.capabilities() == branchStores) && q.returnsValues() &&
		!slices.ContainsFunc(q.Inputs, func(t string) bool { return !q.readableValue(t) }) {
		return true // A call on values in a loop only computes, and so does a lookup. Its panic ends the loop.
	}
	if (s.MayPanic && !q.writerFault()) || s.MayExhaust || s.WritesMemory || s.Allocates {
		return false
	}
	if p.genericLoop() && p.localStructs() && len(q.NewResults) != 0 {
		return true // A constructor only computes a struct.
	}
	if q.snapshotResult() {
		return p.hasMemory() && !p.HasMaps() && q.capabilities() == valueIR &&
			len(q.Callees) == 0 && len(q.TypeArgs) == 0 && (q.Entry.Kind == "return" || q.writerFault() && p.FailureState) &&
			q.writerShape(p.Inputs[p.MemoryWidth()])
	}
	if p.hasMemory() && !p.HasMaps() && !p.genericLoop() && q.copyHelper() {
		return true
	}
	if q.capabilities() != valueIR || len(q.Results) != 1 || !scalarType(q.Results[0]) || len(q.Inputs) == 0 || !scalarTypes(q.Inputs[1:]) || len(q.Callees) != 0 {
		return false
	}
	t := q.Inputs[0]
	if p.hasMemory() {
		return t == p.Inputs[p.MemoryWidth()]
	}
	return p.genericLoop() && s.Parameters[0] == stableBorrow && p.lends(t)
}

// copyHelper reports whether p computes one scalar from copies of values, as do
// all functions that it calls. It cannot tell where the copies came from.
func (p *Program) copyHelper() bool {
	s := summarizeEffects(p)
	return p.capabilities() == valueIR && len(p.Results) == 1 && scalarType(p.Results[0]) && !s.MayPanic && !s.MayExhaust &&
		!slices.ContainsFunc(p.Callees, func(q *Program) bool { return !q.copyHelper() })
}

// lends reports whether a loop can pass a value of type t to a helper: an
// input, or a slice inside the receiver.
func (p *Program) lends(t string) bool {
	return slices.Contains(p.Inputs, t) || (p.ReadOnlyReceiver || p.WritableReceiver) && p.holds(p.Inputs[0], func(leaf string) bool { return leaf == t })
}

func (p *Program) snapshotResult() bool {
	if len(p.Results) == 0 {
		return false
	}
	_, ok := p.Records[p.Results[0]]
	return ok
}

func (p *Program) writerShape(t string) bool {
	w := len(p.Results)
	return w >= 1 && len(p.Inputs) >= w && slices.Equal(p.Inputs[:w], p.Results) && !slices.ContainsFunc(p.Results, func(x string) bool { return x != t }) && scalarTypes(p.Inputs[w:])
}
