package modcontract

import "github.com/nickethier/vergo/internal/logic"

// Bridge describes one inference in the scalar summary calculus. Arguments
// are graphs with one additional input (the final slot) and a conclusion
// Eq(actual, slot). All requirements share the same pre-call context.
// Fact has one additional final input, the fresh result. Its assumptions
// are the same pre-call context, its conclusion the instantiated guarantee.
// Fact is not itself a valid universal claim. It may be consumed only
// through the checked bridge for a verified callee.
type Bridge struct {
	Site         Site
	Callee       Declaration
	Label        string
	Arguments    []*logic.Obligation
	Requirements []*logic.Obligation
	Fact         *logic.Obligation
}

const SummaryVersion = 1
