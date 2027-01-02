package modreplay

import (
	"context"
	"fmt"
	"slices"

	"github.com/nickethier/vergo/internal/condition"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// Confirm pairs a falsified direct caller root with the observed arguments
// of that very call. Failure to replay leaves a candidate unresolved.
func Confirm(ctx context.Context, dir string, sel mc.Selection, p *condition.CallerPlan, index int, inputs []uint64) (mc.Replay, error) {
	var zero mc.Replay
	if p == nil || index < 0 || index >= len(p.Roots) {
		return zero, fmt.Errorf("missing caller root")
	}
	if err := p.Validate(ctx, dir, sel); err != nil {
		return zero, err
	}
	r := p.Roots[index]
	if r.Site == nil || r.Owner != r.Site.Caller {
		return zero, fmt.Errorf("only direct-site replay is supported")
	}
	if ok, err := p.Entries[index].Claim.Eval(inputs); err != nil || ok {
		return zero, fmt.Errorf("input does not falsify caller obligation")
	}
	args, err := Observe(ctx, dir, sel, *r.Site, inputs)
	if err != nil {
		return zero, err
	}
	for _, c := range p.Declarations[r.Site.Callee].Clauses {
		if c.Kind != mc.Requires || c.Label != r.Clause {
			continue
		}
		if ok, err := c.Predicate.Eval(args); err != nil || ok {
			return zero, fmt.Errorf("observed arguments do not reproduce failed requirement")
		}
		if err := p.Validate(ctx, dir, sel); err != nil {
			return zero, err
		}
		return mc.Replay{Site: *r.Site, Clause: c.Label, Inputs: slices.Clone(inputs), Arguments: args}, nil
	}
	return zero, fmt.Errorf("missing reviewed requirement")
}
