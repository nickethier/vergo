package shop

import (
	"errors"
	"strings"
)

func RuleNoTopicsReplaceTopics(p Interests) bool {
	next, err := p.Apply(InterestsChange{Topics: []string{}})
	return err == nil && next.Topics != nil && len(next.Topics) == 0
}

func RuleUnsetTopicsStay(p Interests, name string) bool {
	next, err := p.Apply(InterestsChange{Name: name})
	return err != nil || (next.Topics == nil) == (p.Topics == nil)
}

func RuleEmptyChangeRefused(p Interests) bool {
	_, err := p.Apply(InterestsChange{})
	return err != nil && err.Error() == "nothing to change"
}

func RuleNoTopicsUsesOthers(p Interests, others []string) bool {
	return len(p.Topics) != 0 || len(p.TopicsOr(others)) == len(others)
}

func RuleChosenTopicsKept(p Interests, others []string) bool {
	return p.Topics == nil || len(p.TopicsOr(others)) == len(p.Topics)
}

func RuleUnlimitedTopic(p Interests, topic string) bool {
	n, err := p.LimitFor(topic)
	return p.Limits != nil || n == 10 && err == nil
}

func RuleMissingLimitNamed(topic string) bool {
	_, err := Interests{Limits: map[string]int{}}.LimitFor(topic)
	return err != nil && err.Error() == "no limit for "+topic
}

func RuleProblemShowsMessage(text string) bool {
	return InterestsProblem(errors.New(text)) == "not saved: "+text
}

func RuleLongNameExplained(p Interests, name string) bool {
	_, err := p.Apply(InterestsChange{Name: name})
	return len(name) <= 40 || err != nil && strings.HasPrefix(err.Error(), "the name has ")
}
