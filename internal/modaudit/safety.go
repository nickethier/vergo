package modaudit

import (
	"context"
	"fmt"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// AuditSafety checks the operation implications only. It does not discharge
// caller requirements, implementation guarantees or storage frame claims.
func AuditSafety(ctx context.Context, dir string, sel mc.Selection, p *condition.SafetyPlan) error {
	if p == nil || len(p.Sites) == 0 {
		return fmt.Errorf("no safety obligations")
	}
	if err := p.Validate(ctx, dir, sel); err != nil {
		return err
	}
	var entries []logic.Located
	for _, s := range p.Sites {
		entries = append(entries, logic.Located{Claim: s.Goal, Origin: logic.Origin{Program: s.Owner.Package + "." + s.Owner.Name, Site: fmt.Sprintf("%s %s %s:%d:%d", s.Path, s.Operation, s.At.File, s.At.Line, s.At.Column)}})
	}
	return auditEntries(ctx, entries)
}
