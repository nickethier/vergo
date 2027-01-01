package modpilot

import (
	"context"
	"fmt"
	"reflect"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/modaudit"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// Run keeps discovery, sampling and verification separate. The requested
// build remains independently supplied to every audit. Only try may execute
// the user's code. Status always rediscovers the current scope.
func Run(ctx context.Context, req Request) Report {
	r := Report{Mode: req.Action, Scope: req.Scope, State: "invalid", Discovery: Result{State: "invalid"}, Implementations: Result{State: "unchecked"}, Callers: Result{State: "unchecked"}}
	if !slices.Contains([]string{"status", "try", "verify"}, req.Action) || req.Summaries && req.Action != "verify" || len(req.Scope.Patterns) == 0 {
		r.Discovery.Detail = "expected status, try or verify with an explicit package selection"
		return r
	}
	if req.Safety {
		return runSafety(ctx, req, r)
	}
	src, err := mc.Load(ctx, req.Dir, req.Scope)
	if err != nil {
		r.Discovery.Detail = err.Error()
		return r
	}
	r.Scope = src.Scope
	reg, err := mc.Prepare(src)
	if err != nil {
		r.Discovery.Detail = err.Error()
		return r
	}
	if len(reg) == 0 {
		r.Discovery.Detail = "no visible contract declarations"
		return r
	}
	var targets []mc.Target
	for t := range reg {
		targets = append(targets, t)
	}
	slices.SortFunc(targets, func(a, b mc.Target) int { return strings.Compare(fmt.Sprintf("%#v", a), fmt.Sprintf("%#v", b)) })
	for _, t := range targets {
		d := reg[t]
		row := Declaration{Target: t, Location: d.At.String()}
		for _, c := range d.Clauses {
			label := fmt.Sprintf("%s at %s", c.Label, c.At)
			if c.Kind == mc.Requires {
				row.Requires = append(row.Requires, label)
			} else {
				row.Ensures = append(row.Ensures, label)
			}
		}
		r.Declarations = append(r.Declarations, row)
	}
	r.Inventory, err = mc.DiscoverCalls(src, targets)
	if err != nil {
		r.Discovery.Detail = err.Error()
		return r
	}
	if len(r.Inventory.Gaps) > 0 {
		r.State = "incomplete"
		r.Discovery = Result{"incomplete", r.Inventory.Gaps[0].Reason}
		return r
	}
	r.Discovery = Result{State: "inventoried"}
	if req.Summaries {
		r.Mode = "summaries"
		p, err := condition.Summaries(ctx, req.Dir, req.Scope)
		if err != nil {
			r.State = "blocked"
			r.Callers = Result{"blocked", err.Error()}
			return r
		}
		if !reflect.DeepEqual(p.Inventory, r.Inventory) || !reflect.DeepEqual(p.Declarations, reg) {
			r.State = "invalid"
			r.Discovery = Result{"invalid", "summary source differs from selected inventory"}
			return r
		}
		r.Domains = p.Domains
		if !viable(&r) {
			return r
		}
		r.State = "unproved"
		r.SummaryCalls = len(p.Bridges)
		r.SummaryClaims = len(p.Entries)
		// These are abstract path obligations. Do not report unfolded IDs as checked.
		r.Obligations = nil
		if err := modaudit.AuditSummaries(ctx, req.Dir, req.Scope, p); err != nil {
			r.Implementations = Result{"unproved", err.Error()}
			r.Callers.State = "unproved"
			return r
		}
		r.State = "verified"
		r.Implementations.State = "verified"
		r.Callers.State = "verified"
		return r
	}
	impl, err := condition.Implementations(ctx, req.Dir, req.Scope)
	if err != nil {
		r.State = "blocked"
		r.Implementations = Result{"blocked", err.Error()}
		return r
	}
	if !reflect.DeepEqual(reg, impl.Declarations) {
		r.Discovery = Result{"invalid", "declarations changed during selection"}
		return r
	}
	r.Implementations.State = "planned"
	r.Domains = impl.Domains
	r.Obligations = append(r.Obligations, impl.Roots...)
	callers, err := condition.Callers(ctx, req.Dir, req.Scope)
	if err != nil {
		r.State = "blocked"
		r.Callers = Result{"blocked", err.Error()}
		return r
	}
	if !reflect.DeepEqual(reg, callers.Declarations) || !reflect.DeepEqual(r.Inventory, callers.Inventory) {
		r.Discovery = Result{"invalid", "caller selection changed during planning"}
		return r
	}
	r.Callers.State = "planned"
	r.Obligations = append(r.Obligations, callers.Roots...)
	switch req.Action {
	case "status":
		r.State = "inventoried"
		return r
	case "try":
		tryCallers(ctx, req, callers, &r)
		return r
	}
	if !viable(&r) {
		return r
	}
	r.State = "unproved"

	if err := modaudit.AuditModular(ctx, req.Dir, req.Scope, impl); err != nil {
		r.Implementations = Result{"unproved", err.Error()}
		return r
	}
	r.Implementations.State = "verified"
	if len(callers.Entries) > 0 {
		if err := modaudit.AuditCallers(ctx, req.Dir, req.Scope, callers); err != nil {
			r.Callers = Result{"unproved", err.Error()}
			return r
		}
	}
	r.State = "verified"
	r.Implementations.State = "verified"
	r.Callers.State = "verified"
	if len(callers.Entries) == 0 {
		r.Callers.State = "no-requirements-in-scope"
	}
	return r
}

func viable(r *Report) bool {
	for _, d := range r.Domains {
		if d.Status != mc.Witnessed {
			r.State = string(d.Status)
			r.Implementations = Result{r.State, "domain viability not established for " + d.Target.Name}
			return false
		}
	}
	return true
}
