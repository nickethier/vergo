package condition

import (
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// SafetyPlan is independent of an authored guarantee. It records partial
// checks in execution order. Any gap blocks complete verification.
type SafetyPlan struct {
	Scope   mc.Selection
	Sources []Source
	Sites   []SafetySite
	Gaps    []mc.Gap
}
type SafetySite struct {
	Admissible      int // leading assumptions describing valid input representations
	Owner           mc.Target
	Operation, Path string
	At              core.Location
	Goal            *logic.Obligation
	Inputs          []string
}
