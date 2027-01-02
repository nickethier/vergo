package core

import (
	"fmt"
	"slices"
	"strings"
)

// deriveCapturedLater finds the Step types whose instances Lean cannot derive in
// place, and returns the declarations that derive them after the whole model.
//
// Lean's deriving handlers use the full name of a type, but they resolve it from
// the current namespace. So in Callee0.Callee1, they take Callee0.Callee1.Step
// for Callee0.Callee0.Callee1.Step if an earlier callee declared that one.
func (plan *renderPlan) deriveCapturedLater() string {
	var steps [][]int
	views := map[string]*view{}
	var visit func(plan *renderPlan, path []int)
	visit = func(plan *renderPlan, path []int) {
		if plan.shared {
			return // The model has it somewhere else.
		}
		if plan.layout.stepDeclaration() != "" {
			steps = append(steps, path)
			views[calleePath(path)] = &plan.layout
		}
		for i, child := range plan.children {
			visit(child, append(slices.Clone(path), i))
		}
	}
	visit(plan, nil)
	var b strings.Builder
	for _, path := range steps {
		for n := 1; n <= len(path); n++ {
			other := append(slices.Clone(path[:n]), path...)
			if views[calleePath(other)] != nil && slices.Compare(other, path) < 0 {
				name := calleePath(path)
				views[name].derivesLater = true
				fmt.Fprintf(&b, "deriving instance DecidableEq, Repr for %s.Step\n", name)
				break
			}
		}
	}
	return b.String()
}

func calleePath(path []int) string {
	names := make([]string, len(path))
	for i, id := range path {
		names[i] = CalleeNamespace(id)
	}
	return strings.Join(names, ".")
}
