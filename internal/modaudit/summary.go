package modaudit

import (
	"context"
	"errors"
	"fmt"
	"time"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/leanengine"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// AuditSummaries is the only acceptance path for a symbolic summary plan.
// Neither the conditional Lean bridges nor the local scalar implications
// are sufficient alone. Reconstruct the complete acyclic proof graph first.
func AuditSummaries(ctx context.Context, dir string, sel mc.Selection, p *condition.SummaryPlan) (err error) {
	if p == nil {
		return errors.New("missing summary plan")
	}
	if err = p.Validate(ctx, dir, sel); err != nil {
		return err
	}
	closure, err := logic.NewClosure(p.Entries)
	if err != nil {
		return err
	}
	for _, b := range p.Bridges {
		for _, req := range b.Requirements {
			if goal, _ := closure.Lookup(req.ID()); goal == nil {
				return fmt.Errorf("unbound summary requirement for %v", b.Site)
			}
		}
	}
	if err = auditEntries(ctx, p.Entries); err != nil {
		return err
	}
	if len(p.Bridges) == 0 {
		return nil
	}
	setup, cancel := context.WithTimeout(ctx, 90*time.Second)
	a, err := leanengine.New(setup, leanengine.Persistent)
	cancel()
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, a.Close()) }()
	for _, b := range p.Bridges {
		check, cancel := context.WithTimeout(ctx, 90*time.Second)
		err = a.CheckBridge(check, b)
		cancel()
		if err != nil {
			return fmt.Errorf("%s %s: %w", b.Site.At, b.Label, err)
		}
	}
	return ctx.Err()
}
