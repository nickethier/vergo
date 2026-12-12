// Package records models a quota that can be frozen by policy.
package records

type State struct {
	Remaining uint64
	Accepted  uint
	Frozen    bool
}

type Policy struct {
	Limit   uint64
	Enabled bool
}

func (p Policy) Allows(cost uint64) bool {
	return p.Enabled && cost <= p.Limit
}

// Step returns a new state. Rejected requests leave every field unchanged.
func (s State) Step(policy Policy, cost uint64) State {
	if s.Frozen || !policy.Allows(cost) || cost > s.Remaining {
		return s
	}
	s.Remaining -= cost
	s.Accepted++
	return s
}
