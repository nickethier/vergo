package mbt

import (
	"reflect"
	"slices"

	"github.com/nickethier/vergo/pkg/itf"
)

// Predicate reports whether a trace exercises a scenario.
type Predicate func(*itf.Trace) bool

// AtLeast requires n matching traces across a campaign.
func (p Predicate) AtLeast(n int) CoverageGate {
	return CoverageGate{MinTraces: n, Pred: p}
}

// Action matches at least one invocation of name. Initialization is not a step.
func Action(name string) Predicate {
	return Sequence(name)
}

// Sequence matches actions in order, allowing intervening steps.
func Sequence(first string, rest ...string) Predicate {
	return ordered("", first, rest)
}

// SamePick matches actions in order with the same active pick value in all
// matched steps. For example, SamePick("node", "crash", "restart") requires
// some node to restart after its own crash. Missing picks never match.
func SamePick(pick, first string, rest ...string) Predicate {
	if pick == "" {
		return func(*itf.Trace) bool { return false }
	}
	return ordered(pick, first, rest)
}

func ordered(pick, first string, rest []string) Predicate {
	rest = slices.Clone(rest)
	return func(tr *itf.Trace) bool {
		// Try every starting entity. Greedily taking the first crash can
		// miss a second node that both crashes and restarts.
		for i, s := range tr.States {
			if i == 0 || s.Action != first {
				continue
			}
			key, exists := s.Picks.Raw(pick)
			if pick != "" && !exists {
				continue
			}
			if len(rest) == 0 {
				return true
			}
			next := 0
			for _, step := range tr.States[i+1:] {
				if step.Action != rest[next] {
					continue
				}
				if pick != "" {
					v, ok := step.Picks.Raw(pick)
					if !ok || !reflect.DeepEqual(v, key) {
						continue
					}
				}
				next++
				if next == len(rest) {
					return true
				}
			}
			if pick == "" {
				return false
			}
		}
		return false
	}
}

// Consecutive matches adjacent steps in the given order.
func Consecutive(first string, rest ...string) Predicate {
	names := append([]string{first}, rest...)
	return func(tr *itf.Trace) bool {
	start:
		for i := 1; i+len(names) <= len(tr.States); i++ {
			for j, name := range names {
				if tr.States[i+j].Action != name {
					continue start
				}
			}
			return true
		}
		return false
	}
}

// Reaches matches any state satisfying pred, including the initial state.
func Reaches(pred func(itf.State) bool) Predicate {
	return func(tr *itf.Trace) bool { return slices.ContainsFunc(tr.States, pred) }
}

// Observation matches a boolean state variable that becomes or starts true.
// A Quint observation declaration alone is not included in an ITF state.
// Record the flag as a model variable, or use Reaches for a derived predicate.
func Observation(name string) Predicate {
	return Reaches(func(s itf.State) bool { v, _ := s.Var(name); return v == true })
}

// Transition matches an adjacent pair of states. The action and picks that
// produced the transition are recorded on the second state.
func Transition(pred func(before, after itf.State) bool) Predicate {
	return func(tr *itf.Trace) bool {
		for i := 1; i < len(tr.States); i++ {
			if pred(tr.States[i-1], tr.States[i]) {
				return true
			}
		}
		return false
	}
}
