package condition

import (
	"context"
	"fmt"
	"slices"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// Callers generates the reached-call implications independently of Rule
// selection. Site paths from the inventory never enter the logical context.
func Callers(ctx context.Context, dir string, sel mc.Selection) (*CallerPlan, error) {
	src, err := mc.Load(ctx, dir, sel)
	if err != nil {
		return nil, err
	}
	reg, err := mc.Prepare(src)
	if err != nil {
		return nil, err
	}
	if len(reg) == 0 {
		return nil, fmt.Errorf("no contract declarations")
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
		return nil, fmt.Errorf("caller inventory incomplete: %v", inv.Gaps[0])
	}
	plan := &CallerPlan{Inventory: inv, Declarations: reg}
	var programs []*core.Program
	seen := map[mc.Target]bool{}
	for _, site := range inv.Sites {
		t := site.Caller
		if seen[t] {
			continue
		}
		if t.Instance != "" || t.Receiver != "" {
			return nil, fmt.Errorf("unsupported caller %v", t)
		}
		seen[t] = true
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		p, err := extractProgram(src, t)
		if err != nil {
			return nil, err
		}
		programs = append(programs, p)
	}
	plan.Occurrences, err = mc.Reconcile(src, targets, inv, programs)
	if err != nil {
		return nil, err
	}
	for _, p := range programs {
		f, s, err := scalarFrame(g, p)
		if err != nil {
			return nil, err
		}
		plan.Sources = append(plan.Sources, s)
		if err := f.callerBranch(p.Entry, f.spec.Assumptions, "entry"); err != nil {
			return nil, fmt.Errorf("%s: %w", s.Program, err)
		}
	}
	plan.Entries = g.entries
	if len(g.entries) > 0 {
		if _, err := logic.NewClosure(g.entries); err != nil {
			return nil, err
		}
	}
	// Require a bijection between expected (expansion, clause) pairs and
	// actual emitted claims, even for identical canonical IDs.
	type match struct {
		owner mc.Target
		site  mc.Site
		label string
	}
	expected := map[logic.Origin]match{}
	for _, o := range plan.Occurrences {
		key := o.Source.Callee.Package + "." + o.Source.Callee.Name
		for _, req := range g.clauses[key] {
			origin := logic.Origin{Program: o.Root.Package + "." + o.Root.Name, Site: o.Path + " " + key + " " + req.Label}
			if _, dup := expected[origin]; dup {
				return nil, fmt.Errorf("duplicate occurrence %v", origin)
			}
			expected[origin] = match{o.Root, o.Source, req.Label}
		}
	}
	for _, e := range plan.Entries {
		m, ok := expected[e.Origin]
		if !ok {
			return nil, fmt.Errorf("unexpected caller obligation %v", e.Origin)
		}
		delete(expected, e.Origin)
		plan.Roots = append(plan.Roots, mc.Root{Owner: m.owner, Kind: mc.Caller, Site: &m.site, Clause: m.label, Claim: e.Claim.ID()})
	}
	if len(expected) != 0 {
		return nil, fmt.Errorf("missing caller obligations")
	}
	return plan, nil
}

// A caller need not return normally for a preceding call to have happened.
// Walk only ordered checks and control flow in the outer frame. The
// existing L2 call path evaluates operands and inlines total scalar callees.
func (f *frame) callerBranch(n *core.Node, hyps []uint32, path string) error {
	f.work -= 1 + len(path)
	if f.work < 0 || len(f.spec.Nodes) > logic.MaxItems {
		return logic.ErrLimit
	}
	if f.calls == nil {
		f.calls = map[int]uint32{}
	}
	for _, e := range n.Checks {
		if e.Op != "call" {
			return fmt.Errorf("unsupported partial operation %s before branch exit", e.Op)
		}
		at := f.p.CheckLocation(e)
		site := fmt.Sprintf("%s.call%d[%s:%d:%d]", path, e.Site, at.File, at.Line, at.Column)
		if !f.p.Callees[e.ID].TotalScalarHelper() {
			return fmt.Errorf("unsupported partial callee at %s", site)
		}
		id, err := f.call(e, hyps, site)
		if err != nil {
			return err
		}
		f.calls[e.Site] = id
	}
	switch n.Kind {
	case "return", "panic":
		return nil
	case "branch":
		cond, err := f.expr(n.Cond)
		if err != nil {
			return err
		}
		if err := f.callerBranch(n.Yes, append(slices.Clip(hyps), cond), path+".yes"); err != nil {
			return err
		}
		neg := f.add(logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{cond}})
		return f.callerBranch(n.No, append(hyps, neg), path+".no")
	default:
		return fmt.Errorf("unsupported caller exit %s", n.Kind)
	}
}
