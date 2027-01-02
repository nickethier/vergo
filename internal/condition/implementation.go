package condition

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"slices"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
	"golang.org/x/tools/go/packages"
)

// Implementations generates claims for each reviewed declaration. Partial
// operations are refused before building a logical expression. For the
// total L1 grammar, evaluating a predicate safely means its actual value
// equals itself, including for a predicate that always returns false.
func Implementations(ctx context.Context, dir string, sel mc.Selection) (*ModularPlan, error) {
	src, err := mc.Load(ctx, dir, sel)
	if err != nil {
		return nil, err
	}
	reg, err := mc.Prepare(src)
	if err != nil {
		return nil, err
	}
	if len(reg) == 0 || len(reg) > logic.MaxItems {
		return nil, fmt.Errorf("missing or excessive contract declarations")
	}
	plan := &ModularPlan{Scope: src.Scope, Declarations: reg}
	g := &generator{clauses: map[string][]Requires{}, used: map[string]bool{}, work: 1 << 20, remaining: logic.MaxBytes}
	targets, err := reviewedTargets(reg, g)
	if err != nil {
		return nil, err
	}
	for _, t := range targets {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		p, err := extractProgram(src, t)
		if err != nil {
			return nil, err
		}
		if !p.TotalScalarHelper() {
			return nil, fmt.Errorf("%v: need a total scalar program without implicit assumptions", t)
		}
		if err := plan.implementation(g, p, reg[t]); err != nil {
			return nil, fmt.Errorf("%s: %w", name(p), err)
		}
	}
	plan.Entries = g.entries
	if _, err := logic.NewClosure(plan.Entries); err != nil {
		return nil, err
	}
	return plan, nil
}

func reviewedTargets(reg mc.Registry, g *generator) ([]mc.Target, error) {
	var targets []mc.Target
	for t, d := range reg {
		if t.Receiver != "" || t.Instance != "" {
			return nil, fmt.Errorf("unsupported scalar target %v", t)
		}
		targets = append(targets, t)
		key := t.Package + "." + t.Name
		for _, c := range d.Clauses {
			if c.Kind == mc.Requires {
				g.clauses[key] = append(g.clauses[key], Requires{Program: key, Label: c.Label, Predicate: c.Predicate})
			}
		}
	}
	slices.SortFunc(targets, func(a, b mc.Target) int {
		if a.Package < b.Package || a.Package == b.Package && a.Name < b.Name {
			return -1
		}
		if a == b {
			return 0
		}
		return 1
	})
	return targets, nil
}

func extractProgram(src mc.Source, t mc.Target) (*core.Program, error) {
	var pkg *packages.Package
	for v := range packages.Postorder(slices.Concat(src.Packages, src.Dependencies)) {
		if v.ForTest == "" && v.PkgPath == t.Package {
			pkg = v
			break
		}
	}
	p, err := core.LowerTypedScalar(pkg, t.Name)
	if err != nil {
		return nil, err
	}
	if err := core.Validate(p); err != nil {
		return nil, err
	}
	if p.Package != t.Package || p.Function != t.Name || len(p.TypeArgs) != 0 || p.Erased != 0 || p.NonNilInputs || p.FailureState || p.Recursive || len(p.Unknown) > 0 || len(p.Variables) > 0 || len(core.ModelAssumptions([]*core.Program{p})) != 0 {
		return nil, fmt.Errorf("%v: need a total scalar program without implicit assumptions", t)
	}
	return p, nil
}

func scalarFrame(g *generator, p *core.Program) (frame, Source, error) {
	data, err := json.Marshal(p)
	if err != nil {
		return frame{}, Source{}, err
	}
	s := Source{Program: name(p), IR: sha256.Sum256(data), Signature: fmt.Sprint(p.Inputs, " -> ", p.Results)}
	b := &builder{generator: g, root: s.Program, deps: map[logic.ID]bool{}}
	b.spec.Width = uint8(p.Bits)
	args := make([]uint32, len(p.Inputs))
	for i, t := range p.Inputs {
		var sort logic.Sort
		switch t {
		case "bool":
			sort = logic.Bool
		case "uint8":
			sort = logic.BV8
		case "uint64":
			sort = logic.BV64
		default:
			return frame{}, Source{}, fmt.Errorf("unsupported scalar input %s", t)
		}
		b.spec.Inputs = append(b.spec.Inputs, sort)
		args[i] = b.add(logic.Node{Op: logic.Arg, Sort: sort, Value: uint64(i)})
	}
	for _, c := range g.clauses[s.Program] {
		id, err := b.instantiate(p, args, c)
		if err != nil {
			return frame{}, Source{}, err
		}
		b.spec.Assumptions = append(b.spec.Assumptions, id)
		s.Assumptions = append(s.Assumptions, c.Label)
	}
	return frame{builder: b, p: p, args: args}, s, nil
}

func (plan *ModularPlan) implementation(g *generator, p *core.Program, d mc.Declaration) error {
	f, s, err := scalarFrame(g, p)
	if err != nil {
		return err
	}
	s.Location = core.Location{File: d.At.Filename, Line: d.At.Line, Column: d.At.Column, Origin: "contract"}
	plan.Sources = append(plan.Sources, s)
	domain := domainReport(d)
	if domain.Status == mc.Witnessed && len(s.Assumptions) == 0 {
		domain.Witness = make([]uint64, len(p.Inputs))
	}
	plan.Domains = append(plan.Domains, domain)
	result, err := f.inline(f.spec.Assumptions, "entry")
	if err != nil {
		return err
	}
	emit := func(kind mc.RootKind, label string, id uint32, entry bool) error {
		spec := f.spec
		spec.Conclusion = id
		if entry {
			spec.Assumptions = nil
		} else {
			for dep := range f.deps {
				spec.Dependencies = append(spec.Dependencies, dep)
			}
		}
		e, err := f.emit(spec, string(kind)+" "+label)
		if err != nil {
			return err
		}
		plan.Roots = append(plan.Roots, mc.Root{Kind: kind, Owner: d.Target, Clause: label, Claim: e.Claim.ID()})
		return nil
	}
	// Instantiate guarantees with original parameters and the actual return.
	// A copy adapts the ordered slot types for the shared L2 substituter.
	post := *p
	post.Inputs = slices.Concat(p.Inputs, p.Results)
	values := slices.Concat(f.args, []uint32{result})
	guarantees := map[string]uint32{}
	for _, c := range d.Clauses {
		signature, args := p, f.args
		if c.Kind == mc.Ensures {
			signature, args = &post, values
		}
		id, err := f.instantiate(signature, args, Requires{Program: name(p), Label: c.Label, Predicate: c.Predicate})
		if err != nil {
			return err
		}
		if c.Kind == mc.Ensures {
			guarantees[c.Label] = id
		}
		safe := f.add(logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{id, id}})
		if err := emit(mc.PredicateSafety, c.Label, safe, c.Kind == mc.Requires); err != nil {
			return err
		}
	}
	if len(guarantees) == 0 {
		complete := f.add(logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{result, result}})
		return emit(mc.Implementation, "completion", complete, false)
	}
	for _, c := range d.Clauses {
		if c.Kind == mc.Ensures {
			if err := emit(mc.Implementation, c.Label, guarantees[c.Label], false); err != nil {
				return err
			}
		}
	}
	return nil
}
