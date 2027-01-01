package condition

import (
	"fmt"
	"slices"
	"strconv"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
)

// Match core's resolved target layout, including int, uint and uintptr.
func scalarSort(t string, bits int) logic.Sort {
	if t == "bool" {
		return logic.Bool
	}
	width, signed := core.IntegerLayout(t, bits)
	if width == 0 {
		return 0
	}
	if signed {
		return map[int]logic.Sort{8: logic.I8, 16: logic.I16, 32: logic.I32, 64: logic.I64}[width]
	}
	return map[int]logic.Sort{8: logic.BV8, 16: logic.BV16, 32: logic.BV32, 64: logic.BV64}[width]
}

var ops = map[string]logic.Op{
	"+": logic.Add, "-": logic.Sub, "*": logic.Mul, "convert": logic.Convert,
	"<": logic.Lt, "<=": logic.Le, ">": logic.Lt, ">=": logic.Le, "==": logic.Eq, "!=": logic.Eq, "!": logic.Not,
	"&": logic.BitAnd, "|": logic.BitOr, "^": logic.BitXor, "&^": logic.BitClear, "complement": logic.BitNot,
	"<<": logic.Shl, ">>": logic.Shr,
}

func name(p *core.Program) string { return p.Package + "." + p.Function }

type builder struct {
	*generator
	root string
	spec logic.Spec
	deps map[logic.ID]bool
}

func (b *builder) add(n logic.Node) uint32 {
	i := len(b.spec.Nodes)
	b.spec.Nodes = append(b.spec.Nodes, n)
	return uint32(i)
}

// Account for repeated canonicalization of the shared graph as well as
// retained claim bytes. NewClosure checks the aggregate again.
func (b *builder) emit(s logic.Spec, site string) (logic.Located, error) {
	b.work -= len(s.Nodes) + len(s.Inputs) + len(s.Assumptions) + len(s.Dependencies)
	if b.work < 0 || len(b.entries) >= logic.MaxItems {
		return logic.Located{}, logic.ErrLimit
	}
	o, err := logic.New(s)
	if err != nil {
		return logic.Located{}, err
	}
	b.remaining -= len(o.Bytes()) + len(site) + len(b.root)
	if b.remaining < 0 {
		return logic.Located{}, logic.ErrLimit
	}
	e := logic.Located{Claim: o, Origin: logic.Origin{Program: b.root, Site: site}}
	b.entries = append(b.entries, e)
	return e, nil
}

// Substitute by position, preserving predicate DAG sharing.
func (b *builder) instantiate(p *core.Program, args []uint32, c Requires) (uint32, error) {
	s := c.Predicate.Spec()
	if int(s.Width) != p.Bits || len(s.Inputs) != len(args) || len(s.Assumptions) != 0 || len(s.Dependencies) != 0 {
		return 0, fmt.Errorf("invalid precondition %s for %s", c.Label, c.Program)
	}
	for i, t := range s.Inputs {
		if t != scalarSort(p.Inputs[i], p.Bits) {
			return 0, fmt.Errorf("precondition %s input %d has wrong sort", c.Label, i)
		}
	}
	b.work -= len(s.Nodes) + len(args)
	if b.work < 0 || len(s.Nodes)+len(b.spec.Nodes) > logic.MaxItems {
		return 0, logic.ErrLimit
	}
	ids := make([]uint32, len(s.Nodes))
	for i, n := range s.Nodes {
		if n.Op == logic.Arg {
			ids[i] = args[n.Value]
			continue
		}
		for j, a := range n.Args {
			n.Args[j] = ids[a]
		}
		ids[i] = b.add(n)
	}
	b.used[c.Program] = true
	return ids[s.Conclusion], nil
}

type frame struct {
	*builder
	p      *core.Program
	args   []uint32
	calls  map[int]uint32
	params []uint32
}

func (f *frame) inline(hyps []uint32, path string) (uint32, error) {
	p := f.p
	if scalarSort(p.Results[0], p.Bits) == 0 || p.Erased != 0 ||
		p.NonNilInputs || len(p.Unknown) > 0 || len(p.Variables) > 0 || p.ReturnsReceiver ||
		len(p.NewResults) > 0 || len(p.NilResults) > 0 {
		return 0, blocked("shape", "%s: unsupported control flow, effects or signature", name(p))
	}
	for _, t := range p.Inputs {
		if scalarSort(t, p.Bits) == 0 {
			return 0, blocked("input", "%s: unsupported input %s", name(p), t)
		}
	}
	f.calls = make(map[int]uint32)
	return f.branch(p.Entry, hyps, path)
}

// core.Validate guarantees dominating checks and unique, ordered effect
// sites. Inline at the actual evaluation point, even for a discarded call.
// Subsequent value uses reference the result and never create a second check.
func (f *frame) branch(n *core.Node, hyps []uint32, path string) (uint32, error) {
	f.work -= 1 + len(path)
	if f.work < 0 || len(f.spec.Nodes) > logic.MaxItems {
		return 0, logic.ErrLimit
	}
	for _, e := range n.Checks {
		// Core records representability checks for int arithmetic. With
		// target-width words these operations are total, including overflow.
		// Still lower discarded expressions to catch unsupported operands.
		if e.Type == "int" && (e.Op == "+" || e.Op == "-" || e.Op == "*") {
			if _, err := f.expr(e); err != nil {
				return 0, err
			}
			continue
		}
		at := f.p.CheckLocation(e)
		if e.Op != "call" {
			return 0, blocked("check", "%s:%d:%d: %s %s: unsupported check %s", at.File, at.Line, at.Column, name(f.p), path, e.Op)
		}
		site := fmt.Sprintf("%s.call%d[%s:%d:%d]", path, e.Site, at.File, at.Line, at.Column)
		id, err := f.call(e, hyps, site)
		if err != nil {
			return 0, fmt.Errorf("%s: %w", site, err)
		}
		f.calls[e.Site] = id
	}
	switch n.Kind {
	case "return":
		return f.expr(n.Values[0])
	case "jump":
		// Validated shared continuations are acyclic and call-free.
		// Evaluate each incoming phi argument in the old frame, then bind
		// the entire parameter list at once. Each path consumes work budget.
		next := frame{builder: f.builder, p: f.p, args: f.args, params: make([]uint32, len(n.Values))}
		for i, v := range n.Values {
			id, err := f.expr(v)
			if err != nil {
				return 0, err
			}
			next.params[i] = id
		}
		return next.branch(f.p.Blocks[n.Target-1].Body, hyps, path+".jump")
	case "branch":
		cond, err := f.expr(n.Cond)
		if err != nil {
			return 0, err
		}
		yes, err := f.branch(n.Yes, append(hyps, cond), path+".yes")
		if err != nil {
			return 0, err
		}
		neg := f.add(logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{cond}})
		no, err := f.branch(n.No, append(hyps, neg), path+".no")
		if err != nil {
			return 0, err
		}
		return f.add(logic.Node{Op: logic.Ite, Sort: scalarSort(f.p.Results[0], f.p.Bits), Args: []uint32{cond, yes, no}}), nil
	default:
		return 0, blocked("exit", "%s %s: unsupported exit %s", name(f.p), path, n.Kind)
	}
}

func (f *frame) call(e *core.Expr, hyps []uint32, site string) (uint32, error) {
	p := f.p.Callees[e.ID]
	args, err := f.operands(e)
	if err != nil {
		return 0, err
	}
	for _, c := range f.clauses[name(p)] {
		id, err := f.instantiate(p, args, c)
		if err != nil {
			return 0, err
		}
		claim, err := f.emit(logic.Spec{Width: f.spec.Width, Inputs: f.spec.Inputs, Nodes: f.spec.Nodes, Assumptions: hyps, Conclusion: id}, site+" "+c.Program+" "+c.Label)
		if err != nil {
			return 0, err
		}
		f.deps[claim.Claim.ID()] = true
	}
	// No summaries or imported hypotheses. Nested calls inherit only
	// the root premises and actual path, never the clause just emitted.
	next := frame{builder: f.builder, p: p, args: args}
	return next.inline(hyps, site+".entry")
}

func (f *frame) operands(e *core.Expr) ([]uint32, error) {
	args := make([]uint32, len(e.Args))
	for i, x := range e.Args {
		id, err := f.expr(x)
		if err != nil {
			return nil, err
		}
		args[i] = id
	}
	return args, nil
}

func (f *frame) expr(e *core.Expr) (uint32, error) {
	f.work--
	if f.work < 0 || len(f.spec.Nodes) >= logic.MaxItems {
		return 0, logic.ErrLimit
	}
	t := scalarSort(e.Type, f.p.Bits)
	if t == 0 {
		return 0, blocked("type", "%s: unsupported type %s", name(f.p), e.Type)
	}
	switch e.Op {
	case "param":
		return f.params[e.ID], nil
	case "arg":
		return f.args[e.ID], nil
	case "call":
		id, ok := f.calls[e.Site]
		if !ok {
			return 0, fmt.Errorf("missing call site %d", e.Site)
		}
		return id, nil
	case "const":
		var v uint64
		if t == logic.Bool {
			if e.Value == "true" {
				v = 1
			}
		} else if t.Signed() {
			x, err := strconv.ParseInt(e.Value, 10, t.Bits())
			if err != nil {
				return 0, err
			}
			v = uint64(x) & ((uint64(1) << t.Bits()) - 1)
		} else {
			var err error
			v, err = strconv.ParseUint(e.Value, 10, t.Bits())
			if err != nil {
				return 0, err
			}
		}
		return f.add(logic.Node{Op: logic.Const, Sort: t, Value: v}), nil
	}
	op := ops[e.Op]
	if op == 0 {
		return 0, blocked("operation", "%s: unsupported operation %s", name(f.p), e.Op)
	}
	if (op == logic.Shl || op == logic.Shr) && scalarSort(e.Args[1].Type, f.p.Bits).Signed() {
		return 0, blocked("operation", "%s: unsupported signed shift count", name(f.p))
	}
	args, err := f.operands(e)
	if err != nil {
		return 0, err
	}
	if e.Op == "!=" {
		eq := f.add(logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: args})
		return f.add(logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{eq}}), nil
	}
	if e.Op == ">" || e.Op == ">=" {
		slices.Reverse(args)
	}
	return f.add(logic.Node{Op: op, Sort: t, Args: args}), nil
}
