package modaudit

import (
	"context"
	"errors"

	"github.com/nickethier/vergo/internal/condition"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// AuditCallers regenerates the selected caller inventory and its complete
// plan before auditing every claim. This checks reached calls only within
// the requested scope. It supplies no implementation or summary evidence.
func AuditCallers(ctx context.Context, dir string, sel mc.Selection, plan *condition.CallerPlan) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if plan == nil {
		return errors.New("nil caller plan")
	}
	if err := plan.Validate(ctx, dir, sel); err != nil {
		return err
	}
	return auditEntries(ctx, plan.Entries)
}
