package condition

import (
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// Suggestion has no path into accepted assumptions or evidence. Sufficient
// is a separate implication for review, never an obligation used to verify
// the original program. Affected contains direct callers in the selection.
type Suggestion struct {
	Site       SafetySite
	Affected   []mc.Site
	Candidate  *logic.Obligation
	Sufficient *logic.Obligation
	Domain     mc.Domain
	Detail     string
}
