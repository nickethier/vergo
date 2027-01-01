package modpilot

import (
	"context"
	"fmt"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/modaudit"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

func runSafety(ctx context.Context, req Request, r Report) Report {
	r.Mode = "safety"
	if req.Summaries || req.Action == "try" {
		r.Discovery.Detail = "use --safety alone with status or verify"
		return r
	}
	p, err := condition.Safety(ctx, req.Dir, req.Scope)
	if err != nil {
		r.Discovery.Detail = err.Error()
		return r
	}
	r.Scope = p.Scope
	r.Inventory = mc.Inventory{Scope: p.Scope, Gaps: p.Gaps}
	r.Discovery.State = "inventoried"
	assumptions := map[string][]string{}
	for _, s := range p.Sources {
		assumptions[s.Program] = s.Assumptions
	}
	for _, s := range p.Sites {
		r.Operations = append(r.Operations, Operation{Owner: s.Owner, Operation: s.Operation, Location: fmt.Sprintf("%s:%d:%d", s.At.File, s.At.Line, s.At.Column), Path: s.Path, Inputs: s.Inputs, Assumptions: assumptions[s.Owner.Package+"."+s.Owner.Name], Claim: fmt.Sprintf("%x", s.Goal.ID())})
	}
	if len(p.Gaps) > 0 {
		r.State = "incomplete"
		r.Discovery.State = r.State
		r.Safety = Result{"blocked", p.Gaps[0].Reason}
		return r
	}
	r.State = "inventoried"
	r.Safety.State = "planned"
	if req.Action == "status" {
		if req.Suggest {
			appendAdvice(ctx, req, &r)
		}
		return r
	}
	if err := modaudit.AuditSafety(ctx, req.Dir, req.Scope, p); err != nil {
		r.State = "unproved"
		r.Safety = Result{"unproved", err.Error()}
		return r
	}
	r.State = "verified"
	r.Safety = Result{"verified", "operation implications only, under displayed assumptions"}
	return r
}
