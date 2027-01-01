// Package condition regenerates experimental scalar verification plans from
// Go rules. Generating or validating a plan does not discharge any claim.
package condition

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"reflect"
	"regexp"
	"slices"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
)

// Requires is a reviewed predicate on the ordered inputs of Package.Function.
// Label identifies the clause in the reviewed source. The predicate must be
// unconditional and dependency-free. The caller supplies the complete list
// independently of any proposed plan or proof.
type Requires struct {
	Program, Label string
	Predicate      *logic.Obligation
}

// Source describes one selected declaration and its entire semantic call graph.
// Assumptions gives the reviewed labels in the rule's assumption order.
type Source struct {
	Program, Signature string
	Location           core.Location
	IR                 [sha256.Size]byte
	Assumptions        []string
}

type Plan struct {
	contracts []Requires
	sources   []Source
	roots     []logic.Located
	closure   *logic.Closure
}

func (p *Plan) Manifest() []Source {
	out := slices.Clone(p.sources)
	for i := range out {
		out[i].Assumptions = slices.Clone(out[i].Assumptions)
	}
	return out
}

// Roots retains occurrences, even when distinct rules share a claim.
func (p *Plan) Roots() []logic.Located {
	out := slices.Clone(p.roots)
	for i := range out {
		o := *out[i].Claim
		out[i].Claim = &o
	}
	return out
}

func (p *Plan) Lookup(id logic.ID) (*logic.Obligation, []logic.Origin) {
	return p.closure.Lookup(id)
}

// Validate regenerates from an independent selection, never from p's roots.
// Exact equality includes canonical claim content, every occurrence, the
// source manifest and all dependency and origin records.
func (p *Plan) Validate(dir string, run *regexp.Regexp, contracts []Requires, patterns ...string) error {
	current, err := Generate(dir, run, contracts, patterns...)
	if err != nil {
		return err
	}
	if !reflect.DeepEqual(p, current) {
		return fmt.Errorf("stale or incomplete scalar plan")
	}
	return nil
}

// Generate selects rules as core.Rules does. A blocked rule, an empty
// selection or an unmatched contract invalidates the entire request.
func Generate(dir string, run *regexp.Regexp, contracts []Requires, patterns ...string) (*Plan, error) {
	r, err := core.Rules(dir, run, patterns...)
	if err != nil {
		return nil, err
	}
	return generate(r, contracts)
}

type generator struct {
	clauses         map[string][]Requires
	used            map[string]bool
	entries         []logic.Located
	work, remaining int
}

func generate(report core.RuleReport, contracts []Requires) (*Plan, error) {
	if len(report.Errors) > 0 {
		return nil, fmt.Errorf("rule discovery: %s", report.Errors[0].Message)
	}
	if len(report.Rules) == 0 {
		return nil, fmt.Errorf("no selected rules")
	}
	if max(len(report.Rules), len(contracts)) > logic.MaxItems {
		return nil, logic.ErrLimit
	}
	g := generator{clauses: map[string][]Requires{}, used: map[string]bool{}, work: 1 << 20, remaining: logic.MaxBytes}
	var p Plan
	labels := map[[2]string]bool{}
	for _, c := range contracts {
		key := [2]string{c.Program, c.Label}
		if c.Program == "" || c.Label == "" || c.Predicate == nil || labels[key] {
			return nil, fmt.Errorf("missing or duplicate precondition %q", key)
		}
		g.remaining -= len(c.Label) + len(c.Program) + len(c.Predicate.Bytes())
		if g.remaining < 0 {
			return nil, logic.ErrLimit
		}
		labels[key] = true
		own := *c.Predicate
		c.Predicate = &own
		p.contracts = append(p.contracts, c)
		g.clauses[c.Program] = append(g.clauses[c.Program], c)
	}
	for _, r := range report.Rules {
		at := r.Location
		if r.Issue != nil && r.Issue.Location != nil {
			at = *r.Issue.Location
		}
		source, root, err := g.rule(r)
		if err != nil {
			return nil, fmt.Errorf("%s:%d:%d: %s: %w", at.File, at.Line, at.Column, r.Name, err)
		}
		p.sources = append(p.sources, source)
		p.roots = append(p.roots, root)
	}
	for _, c := range contracts {
		if !g.used[c.Program] {
			return nil, fmt.Errorf("unmatched precondition for %s", c.Program)
		}
	}
	closure, err := logic.NewClosure(g.entries)
	if err != nil {
		return nil, err
	}
	p.closure = closure
	return &p, nil
}

func (g *generator) rule(r core.Rule) (Source, logic.Located, error) {
	var s Source
	var empty logic.Located
	if r.Issue != nil {
		return s, empty, fmt.Errorf("%s", r.Issue.Message)
	}
	p := r.Program
	if r.Status != core.RuleReady || p == nil {
		return s, empty, fmt.Errorf("rule is not ready")
	}
	if err := core.Validate(p); err != nil {
		return s, empty, err
	}
	if p.Package != r.Package || p.Function != r.Name || len(p.Results) != 1 || p.Results[0] != "bool" {
		return s, empty, blocked("signature", "expected matching Boolean rule")
	}
	if !p.TotalScalarHelper() || len(core.ModelAssumptions([]*core.Program{p})) > 0 {
		return s, empty, blocked("totality", "expected total scalar graph without implicit assumptions")
	}
	data, err := json.Marshal(p)
	if err != nil {
		return s, empty, err
	}
	s = Source{Program: name(p), Signature: r.Signature, Location: r.Location, IR: sha256.Sum256(data)}
	b := builder{generator: g, root: s.Program, deps: map[logic.ID]bool{}}
	b.spec.Width = uint8(p.Bits)
	args := make([]uint32, len(p.Inputs))
	for i, t := range p.Inputs {
		sort := scalarSort(t, p.Bits)
		b.spec.Inputs = append(b.spec.Inputs, sort)
		args[i] = b.add(logic.Node{Op: logic.Arg, Sort: sort, Value: uint64(i)})
	}
	for _, c := range g.clauses[s.Program] {
		id, err := b.instantiate(p, args, c)
		if err != nil {
			return s, empty, err
		}
		b.spec.Assumptions = append(b.spec.Assumptions, id)
		s.Assumptions = append(s.Assumptions, c.Label)
	}
	f := frame{builder: &b, p: p, args: args}
	result, err := f.inline(b.spec.Assumptions, "entry")
	if err != nil {
		return s, empty, err
	}
	b.spec.Conclusion = result
	for id := range b.deps {
		b.spec.Dependencies = append(b.spec.Dependencies, id)
	}
	root, err := b.emit(b.spec, "rule")
	return s, root, err
}
