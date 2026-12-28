package shop

import (
	"errors"
	"fmt"
)

// Interests is what a customer chose to hear about. Nil Topics means that the customer never
// chose any. An empty list means that they want none.
type Interests struct {
	Name   string
	Topics []string
	Limits map[string]int
}

// InterestsChange is a request to change preferences. Nil fields stay as they are.
type InterestsChange struct {
	Name   string
	Topics []string
	Limits map[string]int
}

var ErrNoChange = errors.New("nothing to change")

// Apply returns the preferences after a change, or the old ones and an error.
func (p Interests) Apply(c InterestsChange) (Interests, error) {
	if c.Name == "" && c.Topics == nil && c.Limits == nil {
		return p, ErrNoChange
	}
	if len(c.Name) > 40 {
		return p, fmt.Errorf("the name has %d bytes, but 40 is the most", len(c.Name))
	}
	next := p
	if c.Name != "" {
		next.Name = c.Name
	}
	if c.Topics != nil {
		next.Topics = c.Topics
	}
	if c.Limits != nil {
		next.Limits = c.Limits
	}
	return next, nil
}

// TopicsOr returns the topics, or others if the customer never chose any.
func (p Interests) TopicsOr(others []string) []string {
	if p.Topics == nil {
		return others
	}
	return p.Topics
}

// LimitFor returns the limit for a topic. Without any limits it is 10.
func (p Interests) LimitFor(topic string) (int, error) {
	if p.Limits == nil {
		return 10, nil
	}
	n, ok := p.Limits[topic]
	if !ok {
		return 0, errors.New("no limit for " + topic)
	}
	return n, nil
}

// InterestsProblem is what a page says about an error.
func InterestsProblem(err error) string {
	switch {
	case err == nil:
		return "saved"
	case errors.Is(err, ErrNoChange):
		return "nothing new"
	}
	return "not saved: " + err.Error()
}
