package incremental

import (
	"github.com/nickethier/vergo/internal/condition"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// ModularReport binds the regenerated pair of plans to a single checked
// decision. Only the experimental Lean policy can authorize this decision.
// Cached candidates are always rechecked. No production receipt is issued.
type ModularReport struct {
	Report
	Binding        [32]byte
	Scope          mc.Selection
	Implementation *condition.ModularPlan
	Callers        *condition.CallerPlan
}
