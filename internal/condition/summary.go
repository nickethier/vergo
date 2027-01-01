package condition

import (
	"context"
	"fmt"
	"maps"
	"slices"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// Summaries generates a compositional proof plan. Each implementation
// is checked once, before any client. Calls never inline a contracted
// body. Missing, cyclic or partial implementations block this mode.
func Summaries(ctx context.Context, dir string, sel mc.Selection) (*SummaryPlan, error) {
	src, err := mc.Load(ctx, dir, sel)
	if err != nil {
		return nil, err
	}
	reg, err := mc.Prepare(src)
	if err != nil {
		return nil, err
	}
	if len(reg) == 0 {
		return nil, fmt.Errorf("no contracts for summary checking")
	}
	g := &generator{clauses: map[string][]Requires{}, used: map[string]bool{}, work: 1 << 20, remaining: logic.MaxBytes}
	targets, err := reviewedTargets(reg, g)
	if err != nil {
		return nil, err
	}
	inv, err := mc.DiscoverCalls(src, targets)
	if err != nil {
		return nil, err
	}
	if len(inv.Gaps) > 0 {
		return nil, fmt.Errorf("incomplete summary inventory: %v", inv.Gaps[0])
	}
	plan := &SummaryPlan{Version: mc.SummaryVersion, Inventory: inv, Declarations: reg}
	progs := map[mc.Target]*core.Program{}
	var callers []*core.Program
	order := slices.Clone(targets)
	for _, s := range inv.Sites {
		if progs[s.Caller] != nil {
			continue
		}
		if s.Caller.Instance != "" || s.Caller.Receiver != "" {
			return nil, fmt.Errorf("unsupported summary caller %v", s.Caller)
		}
		p, err := extractProgram(src, s.Caller)
		if err != nil {
			return nil, err
		}
		progs[s.Caller] = p
		callers = append(callers, p)
		if _, ok := reg[s.Caller]; !ok {
			order = append(order, s.Caller)
		}
	}
	occ, err := mc.Reconcile(src, targets, inv, callers)
	if err != nil {
		return nil, err
	}
	direct := map[mc.Target]map[int]mc.Site{}
	for _, o := range occ {
		if o.Root != o.Source.Caller {
			continue
		}
		if direct[o.Root] == nil {
			direct[o.Root] = map[int]mc.Site{}
		}
		direct[o.Root][o.Local] = o.Source
	}
	state := map[mc.Target]uint8{}
	var visit func(mc.Target) error
	visit = func(t mc.Target) error {
		if err := ctx.Err(); err != nil {
			return err
		}
		if state[t] == 2 {
			return nil
		}
		if state[t] == 1 {
			return fmt.Errorf("circular summary %v", t)
		}
		state[t] = 1
		p := progs[t]
		if p == nil {
			var err error
			p, err = extractProgram(src, t)
			if err != nil {
				return err
			}
		}
		if !p.TotalScalarHelper() || len(p.Blocks) > 0 {
			return fmt.Errorf("unsupported summary program %v", t)
		}
		for _, callee := range p.Callees {
			target := mc.Target{Package: callee.Package, Name: callee.Function}
			if _, ok := reg[target]; !ok {
				return fmt.Errorf("missing summary for %v", target)
			}
			if err := visit(target); err != nil {
				return err
			}
		}
		f, s, err := scalarFrame(g, p)
		if err != nil {
			return err
		}
		f.calls = map[int]uint32{}
		plan.Sources = append(plan.Sources, s)
		if d, ok := reg[t]; ok {
			domain := domainReport(d)
			if domain.Status == mc.Witnessed && len(s.Assumptions) == 0 {
				domain.Witness = make([]uint64, len(p.Inputs))
			}
			plan.Domains = append(plan.Domains, domain)
		}
		b := summaryFrame{frame: f, plan: plan, sites: direct[t], owner: t}
		if err := b.walk(p.Entry, f.spec.Assumptions, "entry"); err != nil {
			return fmt.Errorf("%s: %w", s.Program, err)
		}
		if len(b.sites) != 0 {
			return fmt.Errorf("unconsumed summary sites")
		}
		state[t] = 2
		return nil
	}
	for _, t := range order {
		if err := visit(t); err != nil {
			return nil, err
		}
	}
	plan.Entries = g.entries
	if _, err := logic.NewClosure(plan.Entries); err != nil {
		return nil, err
	}
	return plan, nil
}

type summaryFrame struct {
	frame
	plan  *SummaryPlan
	sites map[int]mc.Site
	owner mc.Target
}

func (f summaryFrame) walk(n *core.Node, hyps []uint32, path string) error {
	f.work -= 1 + len(path)
	if f.work < 0 {
		return logic.ErrLimit
	}
	for _, e := range n.Checks {
		site, ok := f.sites[e.Site]
		if !ok || e.Op != "call" {
			return fmt.Errorf("unsupported or unselected summary check")
		}
		delete(f.sites, e.Site)
		facts, err := f.apply(e, site, hyps, path)
		if err != nil {
			return err
		}
		hyps = slices.Concat(hyps, facts)
	}
	switch n.Kind {
	case "branch":
		cond, err := f.expr(n.Cond)
		if err != nil {
			return err
		}
		yes := f
		yes.calls = maps.Clone(f.calls)
		if err := yes.walk(n.Yes, append(slices.Clip(hyps), cond), path+".yes"); err != nil {
			return err
		}
		neg := f.add(logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{cond}})
		return f.walk(n.No, append(hyps, neg), path+".no")
	case "return":
		d, contracted := f.plan.Declarations[f.owner]
		if !contracted {
			return nil
		}
		result, err := f.expr(n.Values[0])
		if err != nil {
			return err
		}
		guarantees, err := f.posts(f.p, d, f.args, result)
		if err != nil {
			return err
		}
		if len(guarantees) == 0 {
			guarantees = []postSlot{{"completion", f.add(logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{result, result}})}}
		}
		for _, post := range guarantees {
			s := f.spec
			s.Assumptions = hyps
			s.Conclusion = post.slot
			if _, err := f.emit(s, path+" implementation "+post.label); err != nil {
				return err
			}
		}
		return nil
	default:
		return fmt.Errorf("unsupported exit %s", n.Kind)
	}
}

type postSlot struct {
	label string
	slot  uint32
}

func (f summaryFrame) posts(p *core.Program, d mc.Declaration, args []uint32, result uint32) ([]postSlot, error) {
	sig := *p
	sig.Inputs = slices.Concat(p.Inputs, p.Results)
	var posts []postSlot
	for _, c := range d.Clauses {
		if c.Kind != mc.Ensures {
			continue
		}
		id, err := f.instantiate(&sig, append(slices.Clip(args), result), Requires{Program: name(p), Label: c.Label, Predicate: c.Predicate})
		if err != nil {
			return nil, err
		}
		posts = append(posts, postSlot{c.Label, id})
	}
	return posts, nil
}

func (f summaryFrame) apply(e *core.Expr, site mc.Site, hyps []uint32, path string) ([]uint32, error) {
	p := f.p.Callees[e.ID]
	d := f.plan.Declarations[site.Callee]
	if name(p) != site.Callee.Package+"."+site.Callee.Name || site.Caller != f.owner {
		return nil, fmt.Errorf("mismatched summary target")
	}
	actuals, err := f.operands(e)
	if err != nil {
		return nil, err
	}
	bridge := mc.Bridge{Site: site, Callee: d}
	for _, id := range actuals {
		s := f.spec
		sort := s.Nodes[id].Sort
		slot := uint32(len(s.Nodes))
		s.Nodes = append(slices.Clip(s.Nodes), logic.Node{Op: logic.Arg, Sort: sort, Value: uint64(len(s.Inputs))}, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{id, slot}})
		s.Inputs = append(slices.Clip(s.Inputs), sort)
		s.Conclusion = slot + 1
		s.Assumptions = nil
		graph, err := f.bridgeTerm(s)
		if err != nil {
			return nil, err
		}
		bridge.Arguments = append(bridge.Arguments, graph)
	}
	for _, req := range f.clauses[name(p)] {
		id, err := f.instantiate(p, actuals, req)
		if err != nil {
			return nil, err
		}
		s := f.spec
		s.Assumptions = hyps
		s.Conclusion = id
		goal, err := f.emit(s, fmt.Sprintf("%s.call%d %s %s", path, e.Site, name(p), req.Label))
		if err != nil {
			return nil, err
		}
		bridge.Requirements = append(bridge.Requirements, goal.Claim)
	}
	sort := map[string]logic.Sort{"bool": logic.Bool, "uint8": logic.BV8, "uint64": logic.BV64}[p.Results[0]]
	if sort == 0 {
		return nil, fmt.Errorf("unsupported result %s", p.Results[0])
	}
	result := f.add(logic.Node{Op: logic.Arg, Sort: sort, Value: uint64(len(f.spec.Inputs))})
	f.spec.Inputs = append(f.spec.Inputs, sort)
	f.calls[e.Site] = result
	posts, err := f.posts(p, d, actuals, result)
	if err != nil {
		return nil, err
	}
	var facts []uint32
	for _, post := range posts {
		s := f.spec
		s.Assumptions = hyps
		s.Conclusion = post.slot
		bridge.Fact, err = f.bridgeTerm(s)
		if err != nil {
			return nil, err
		}
		bridge.Label = post.label
		f.plan.Bridges = append(f.plan.Bridges, bridge)
		facts = append(facts, post.slot)
	}
	return facts, nil
}

func (f summaryFrame) bridgeTerm(s logic.Spec) (*logic.Obligation, error) {
	f.work -= len(s.Nodes) + len(s.Inputs) + len(s.Assumptions)
	if f.work < 0 {
		return nil, logic.ErrLimit
	}
	o, err := logic.New(s)
	if err != nil {
		return nil, err
	}
	f.remaining -= len(o.Bytes())
	if f.remaining < 0 {
		return nil, logic.ErrLimit
	}
	return o, nil
}
