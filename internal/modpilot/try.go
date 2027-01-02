package modpilot

import (
	"context"
	"errors"
	"fmt"
	"time"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/modreplay"
)

// tryCallers is for explicit try requests on trusted packages. Only a
// failing model assignment can trigger native Go execution. Confirm
// independently regenerates the plan and checks the exact observed site.
func tryCallers(ctx context.Context, req Request, plan *condition.CallerPlan, r *Report) {
	r.State = "unproved"
	r.Callers = Result{State: r.State, Detail: "no direct caller obligations to sample"}
	r.Violations = nil
	if req.Action != "try" || plan == nil || len(plan.Roots) != len(plan.Entries) || len(plan.Inventory.Gaps) != 0 {
		r.Callers.Detail = "expected an explicit try request and a complete caller plan"
		return
	}
	const maxReplays = 16
	var sampled, replays, unresolved int
	firstIssue := ""
	issue := func(err error) {
		unresolved++
		if firstIssue == "" {
			firstIssue = err.Error()
		}
	}
	for i, root := range plan.Roots {
		if err := ctx.Err(); err != nil {
			issue(err)
			break
		}
		claim := plan.Entries[i].Claim
		if root.Kind != mc.Caller || root.Site == nil || claim == nil || root.Claim != claim.ID() {
			issue(errors.New("invalid caller obligation"))
			continue
		}
		// Inlined copies use the outer caller's input space. Confirm only
		// accepts witnesses for the direct caller at its own source site.
		if root.Owner != root.Site.Caller {
			continue
		}
		inputs, err := probeCaller(ctx, claim)
		if err != nil {
			issue(err)
			continue
		}
		sampled++
		if inputs == nil {
			continue
		}
		if replays >= maxReplays {
			issue(errors.New("native replay budget exhausted"))
			continue
		}
		replays++
		replayCtx, cancel := context.WithTimeout(ctx, 90*time.Second)
		witness, err := modreplay.Confirm(replayCtx, req.Dir, req.Scope, plan, i, inputs)
		cancel()
		if err != nil {
			issue(fmt.Errorf("%s: %w", root.Site.At, err))
			continue
		}
		r.Violations = append(r.Violations, witness)
	}
	if sampled == 0 && unresolved == 0 {
		return
	}
	if len(r.Violations) > 0 {
		r.State = "violation"
	} else if unresolved == 0 {
		r.State = "sampled"
	}
	detail := fmt.Sprintf("sampled %d direct caller obligations, confirmed %d violations", sampled, len(r.Violations))
	if unresolved > 0 {
		detail += fmt.Sprintf(", %d unresolved (%s)", unresolved, firstIssue)
	}
	r.Callers = Result{State: r.State, Detail: detail}
}

// Probe a fixed number of boundary patterns independent of arity. Eval
// checks the implication, including the caller domain and the reached path.
// A nil slice denotes no candidate. A zero-argument failure returns [].
func probeCaller(ctx context.Context, claim *logic.Obligation) ([]uint64, error) {
	spec := claim.Spec()
	inputs := make([]uint64, len(spec.Inputs))
	const high = ^uint64(0)
	for _, pair := range [...][2]uint64{{0, 0}, {0, 1}, {1, 0}, {1, 1}, {high, 0}, {0, high}, {high, 1}, {1, high}, {high, high}} {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		for i, sort := range spec.Inputs {
			v := pair[i%2]
			switch sort {
			case logic.Bool:
				v &= 1
			case logic.BV8:
				v &= 255
			case logic.BV64:
			default:
				return nil, fmt.Errorf("unsupported probe sort %v", sort)
			}
			inputs[i] = v
		}
		ok, err := claim.Eval(inputs)
		if err != nil {
			return nil, err
		}
		if !ok {
			return inputs, nil
		}
	}
	return nil, nil
}
