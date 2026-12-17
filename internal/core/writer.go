package core

import (
	"fmt"
	"go/token"
	"reflect"

	"golang.org/x/tools/go/ssa"
)

func writerTarget(c *ssa.Call) *ssa.Function {
	f := c.Call.StaticCallee()
	if f == nil || f.Signature.Recv() != nil || pairSignature(f.Signature) == nil {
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
	t := l.p.Inputs[2]
	if f.Pkg == nil || f.Parent() != nil || f.Synthetic != "" || f.Signature.Results().Len() != 0 || l.graph.active[f] || l.typ(pairSignature(f.Signature)) != t {
		return nil, false, l.fail(c, "expected direct two-pointer writer with no results")
	}
	f.Pkg.Build()
	if len(f.Blocks) != 1 || !localAccesses(f.Params[0], true) || !localAccesses(f.Params[1], true) {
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
	// Reuse ordered pair loads and stores. Identities are resolved here, so
	// bind argument numbers for the eventual value-only interface.
	q := &Program{
		Version: wireVersion(pairSnapshots), Bits: l.bits, Package: f.Pkg.Pkg.Path(), Function: f.Name(),
		Records: l.p.Records, Inputs: []string{"uintptr", "uintptr", t, t}, Results: []string{t, t}, FailureState: true,
	}
	r := lowering{graph: l.graph, p: q, f: f, active: map[*ssa.BasicBlock]bool{}, seen: map[*ssa.BasicBlock]bool{}}
	r.initLocations()
	args := c.Call.Args
	roots := partition{}
	local := bindings{}
	e := &Expr{Op: "call", Type: "tuple", ID: len(l.p.Callees)}
	for i, a := range args {
		var x *Expr
		if i < 2 {
			root, ok := l.object(a)
			if !ok || (a != l.f.Params[0] && a != l.f.Params[1]) {
				return nil, false, l.fail(c, "writer requires caller-owned pointers")
			}
			roots[i] = root
			r.objects[i] = i
			if root == absent {
				r.objects[i] = absent
				x = l.zeroRecord(t)
			} else {
				if i == 1 && root == roots[0] {
					r.objects[i] = 0
				}
				x = env[l.f.Params[root]]
			}
		} else {
			x = l.value(env, a)
			if x == nil || !scalarType(x.Type) {
				return nil, false, l.fail(c, "expected scalar writer argument")
			}
			q.Inputs = append(q.Inputs, x.Type)
		}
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
	q.Version = wireVersion(valueIR)
	q.Inputs = q.Inputs[2:]
	q.FailureState = false
	l.p.Callees = append(l.p.Callees, q)
	l.renderSite(e, c.Pos())
	l.p.locations.checks[e] = l.site(c)
	for i, root := range roots {
		if root != absent && r.objects[i] == i {
			env[l.f.Params[root]] = &Expr{Op: "extract", Type: t, ID: i, Args: []*Expr{e}}
		}
	}
	return e, fault, nil
}

func (l *lowering) pointerState(env bindings) []*Expr {
	return l.pairState([2]*Expr{env[l.f.Params[0]], env[l.f.Params[1]]})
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

// A projected slot either keeps its pre-call value or receives the same
// live argument's final snapshot. The only unprojected arguments of a
// failing writer are nil placeholders, which must remain untouched.
func (p *Program) validateProjection(n *Node, call *Expr) error {
	before := n.OnFailure[len(n.Checks)-1]
	var projected [2]bool
	for i, v := range n.Values {
		if reflect.DeepEqual(v, before[i]) {
			continue
		}
		if v.Op != "extract" || !reflect.DeepEqual(v.Args[0], call) || !reflect.DeepEqual(call.Args[v.ID], before[i]) || projected[v.ID] {
			return fmt.Errorf("invalid writer failure projection")
		}
		projected[v.ID] = true
	}
	q := p.callee(call.ID)
	zero := (&lowering{p: p}).zeroRecord(q.Inputs[0])
	for i, used := range projected {
		if !used && (!reflect.DeepEqual(call.Args[i], zero) || !reflect.DeepEqual(q.Entry.Values[i], &Expr{Op: "arg", Type: q.Inputs[i], ID: i})) {
			return fmt.Errorf("lost writer failure snapshot")
		}
	}
	return nil
}
