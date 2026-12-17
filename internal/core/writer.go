package core

import (
	"go/token"
	"reflect"
	"slices"

	"golang.org/x/tools/go/ssa"
)

func writerTarget(c *ssa.Call) *ssa.Function {
	f := c.Call.StaticCallee()
	if f == nil || f.Signature.Recv() != nil || f.Signature.Results().Len() != 0 || recordSignature(f.Signature).elem == nil {
		return nil
	}
	return f
}

// Checks in a pointer caller use the state immediately before the call.
// A writer fault is a distinct exit with the updated state.
func (l *lowering) composedCheck(env bindings, c *ssa.Call) (*Expr, bool, error) {
	if l.beforeCheck != nil {
		if f := writerTarget(c); f != nil {
			before := l.pointerState(env)
			e, fault, err := l.writerCall(env, c, f)
			if err == nil {
				l.beforeCheck[e] = before
			}
			return e, fault, err
		}
	}
	e, err := l.compositionCall(env, c, [2]*Expr{})
	if err == nil && l.beforeCheck != nil {
		l.beforeCheck[e] = l.pointerState(env)
	}
	return e, false, err
}

// A straight-line writer has a statically known first nil access in each
// identity partition. Preserve the fault and store in the helper. A
// failing specialization has only a failure continuation, which remaps
// snapshots from formal parameter order to the caller's live objects.
func (l *lowering) writerCall(env bindings, c *ssa.Call, f *ssa.Function) (*Expr, bool, error) {
	b := recordSignature(f.Signature)
	t := l.store.elem
	if f.Pkg == nil || f.Parent() != nil || f.Synthetic != "" || l.graph.active[f] || l.typ(b.elem) != t {
		return nil, false, l.fail(c, "expected direct record writer with no results")
	}
	f.Pkg.Build()
	if len(f.Blocks) != 1 || slices.ContainsFunc(f.Params[:b.width], func(a *ssa.Parameter) bool { return !localAccesses(a, true) }) {
		return nil, false, l.fail(c, "expected straight-line writer with nonescaping arguments")
	}
	// Check the whole body, including instructions beyond an early fault.
	for _, inst := range f.Blocks[0].Instrs {
		for _, a := range inst.Operands(nil) {
			if _, global := (*a).(*ssa.Global); global {
				return nil, false, l.fail(c, "global access in snapshot writer")
			}
		}
		switch v := inst.(type) {
		case *ssa.FieldAddr, *ssa.Store, *ssa.UnOp, *ssa.Field, *ssa.Convert, *ssa.ChangeType, *ssa.Return:
			continue
		case *ssa.BinOp:
			if v.Op != token.QUO && v.Op != token.REM && v.Op != token.SHL && v.Op != token.SHR {
				continue
			}
		}
		return nil, false, l.fail(c, "unsupported operation in snapshot writer")
	}
	// A specialized helper receives values only. Its independent cell
	// numbers are assigned by first occurrence in formal parameter order.
	q := &Program{
		Version: wireVersion(valueIR), Bits: l.bits, Package: f.Pkg.Pkg.Path(), Function: f.Name(),
		Records: l.p.Records, FailureState: true,
	}
	r := lowering{graph: l.graph, p: q, f: f, active: map[*ssa.BasicBlock]bool{}, seen: map[*ssa.BasicBlock]bool{},
		store: newRecordStore(f, b.width, t), objects: make([]int, b.width)}
	r.initLocations()
	roots := make([]int, b.width)
	local := bindings{}
	e := &Expr{Op: "call", Type: "tuple", ID: len(l.p.Callees)}
	if b.width == 1 {
		e.Type = t
	}
	for i, a := range c.Call.Args {
		var x *Expr
		if i < b.width {
			ref := l.reference(env, a)
			if ref == nil || ref.ID >= len(l.objects) {
				return nil, false, l.fail(c, "writer requires caller-owned pointers")
			}
			roots[i] = ref.ID
			if ref.ID == absent {
				r.objects[i] = absent
				x = l.zeroRecord(t)
			} else {
				r.objects[i] = slices.Index(roots[:i+1], ref.ID)
				x = env[l.store.cells[ref.ID]]
			}
			q.Results = append(q.Results, t)
		} else {
			x = l.value(env, a)
			if x == nil || !scalarType(x.Type) {
				return nil, false, l.fail(c, "expected scalar writer argument")
			}
		}
		q.Inputs = append(q.Inputs, x.Type)
		e.Args = append(e.Args, x)
		local[f.Params[i]] = &Expr{Op: "arg", ID: i, Type: x.Type}
	}
	n, err := r.walk(nil, f.Blocks[0], local, nil)
	if err != nil {
		return nil, false, err
	}
	fault := n.Kind == "panic"
	if fault {
		n.Kind = "nilFault"
	}
	q.Entry = n
	q.FailureState = false
	l.p.Callees = append(l.p.Callees, q)
	l.renderSite(e, c.Pos())
	l.p.locations.checks[e] = l.site(c)
	for i, root := range roots {
		if root != absent && r.objects[i] == i {
			output := e
			if b.width > 1 {
				output = &Expr{Op: "extract", Type: t, ID: i, Args: []*Expr{e}}
			}
			env[l.store.cells[root]] = output
		}
	}
	return e, fault, nil
}

func (l *lowering) pointerState(env bindings) []*Expr {
	return l.projectRoots(func(i int) *Expr { return env[l.store.cells[i]] })
}

func (l *lowering) attachFailures(n *Node) {
	if n == nil {
		return
	}
	for _, e := range n.Checks {
		n.OnFailure = append(n.OnFailure, l.beforeCheck[e])
	}
	l.attachFailures(n.Yes)
	l.attachFailures(n.No)
}

// A nil fault is the sole exit of this straight-line specialization.
func (p *Program) writerFault() bool {
	return p.Entry != nil && p.Entry.Kind == "nilFault"
}

// Each live caller cell can receive at most one projection. Repeated
// caller roots are checked for equal snapshots separately by validPath.
// Repeated helper formals resolve to the same output. An unused nil
// placeholder must pass through the helper unchanged.
func (p *Program) validProjection(n *Node, part []int) bool {
	last := len(n.Checks) - 1
	call, before := n.Checks[last], n.OnFailure[last]
	q := p.callee(call.ID)
	projected := make([]bool, len(q.Results))
	for i, v := range n.Values {
		if part[i] != i || reflect.DeepEqual(v, before[i]) {
			continue
		}
		if v.Op != "extract" || !reflect.DeepEqual(v.Args[0], call) || projected[v.ID] || !reflect.DeepEqual(call.Args[v.ID], before[i]) {
			return false
		}
		projected[v.ID] = true
	}
	zero := (&lowering{p: p}).zeroRecord(q.Inputs[0])
	for i, used := range projected {
		if used || reflect.DeepEqual(call.Args[i], zero) && reflect.DeepEqual(q.Entry.Values[i], &Expr{Op: "arg", Type: q.Inputs[i], ID: i}) {
			continue
		}
		alias := false
		for j := 0; j < i; j++ {
			if projected[j] && reflect.DeepEqual(call.Args[i], call.Args[j]) && reflect.DeepEqual(q.Entry.Values[i], q.Entry.Values[j]) {
				alias = true
				break
			}
		}
		if !alias {
			return false
		}
	}
	return true
}
