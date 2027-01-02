package modaudit

import (
	"context"
	"fmt"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// AuditSuggestions checks only the sufficiency implications regenerated
// from current source. This cannot establish the unrestricted safety goals,
// or show that any particular restriction is necessary.
func AuditSuggestions(ctx context.Context, dir string, sel mc.Selection) error {
	proposals, err := condition.Suggest(ctx, dir, sel)
	if err != nil {
		return err
	}
	var entries []logic.Located
	for _, s := range proposals {
		o := logic.Origin{Program: s.Site.Owner.Package + "." + s.Site.Owner.Name, Site: fmt.Sprintf("review %s %s:%d:%d", s.Site.Path, s.Site.At.File, s.Site.At.Line, s.Site.At.Column)}
		entries = append(entries, logic.Located{Claim: s.Sufficient, Origin: o})
	}
	return auditEntries(ctx, entries)
}
