package condition

import (
	"errors"
	"fmt"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
)

// InventoryGoal measures one discovered rule without contracts. Never use
// this diagnostic in place of selection, dependency or source validation.
func InventoryGoal(r core.Rule) (*logic.Obligation, string, error) {
	p, err := generate(core.RuleReport{Rules: []core.Rule{r}}, nil)
	if err != nil {
		var b *blocker
		switch {
		case r.Status != core.RuleReady:
			return nil, "discovery", err
		case errors.Is(err, logic.ErrLimit):
			return nil, "limit", err
		case errors.As(err, &b):
			return nil, b.kind, err
		default:
			return nil, "validation", err
		}
	}
	roots := p.Roots()
	if len(roots) != 1 || len(roots[0].Claim.Spec().Dependencies) > 0 {
		return nil, "dependencies", fmt.Errorf("expected one independent root")
	}
	return roots[0].Claim, "", nil
}

type blocker struct{ kind, message string }

func (b *blocker) Error() string { return b.message }
func blocked(kind, format string, args ...any) error {
	return &blocker{kind, fmt.Sprintf(format, args...)}
}
