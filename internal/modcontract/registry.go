package modcontract

import (
	"fmt"
	"slices"
)

// Collect validates normalized declarations before indexing by target. The
// frontend supplies direct dependencies on other specifications (including
// those reached through predicate helpers), separately from executable calls.
func Collect(decls []Declaration, uses map[Target][]Target) (Registry, error) {
	out := Registry{}
	var width uint8
	for _, d := range decls {
		if d.Target.Package == "" || d.Target.Name == "" || len(d.Clauses) == 0 {
			return nil, fmt.Errorf("incomplete contract at %s", d.At)
		}
		if prev, ok := out[d.Target]; ok {
			return nil, fmt.Errorf("duplicate contract for %v at %s and %s", d.Target, prev.At, d.At)
		}
		labels := map[string]bool{}
		d.Clauses = slices.Clone(d.Clauses)
		for i, c := range d.Clauses {
			if c.Label == "" || labels[c.Label] || (c.Kind != Requires && c.Kind != Ensures) || c.Predicate == nil {
				return nil, fmt.Errorf("invalid clause %q at %s", c.Label, c.At)
			}
			labels[c.Label] = true
			p := *c.Predicate
			spec := p.Spec()
			if width == 0 {
				width = spec.Width
			}
			if width == 0 || width != spec.Width || len(spec.Assumptions) != 0 || len(spec.Dependencies) != 0 {
				return nil, fmt.Errorf("invalid scalar predicate %q at %s", c.Label, c.At)
			}
			d.Clauses[i].Predicate = &p
		}
		out[d.Target] = d
	}
	// Remove dependency-free targets first. Never recurse on input-sized chains.
	pending := make(map[Target]int, len(out))
	callers := map[Target][]Target{}
	for owner, refs := range uses {
		if _, ok := out[owner]; !ok {
			return nil, fmt.Errorf("unknown contract owner %v", owner)
		}
		for _, ref := range refs {
			if _, ok := out[ref]; !ok {
				return nil, fmt.Errorf("missing contract dependency %v", ref)
			}
			pending[owner]++
			callers[ref] = append(callers[ref], owner)
		}
	}
	var ready []Target
	for t := range out {
		if pending[t] == 0 {
			ready = append(ready, t)
		}
	}
	for len(ready) > 0 {
		t := ready[0]
		ready = ready[1:]
		for _, owner := range callers[t] {
			pending[owner]--
			if pending[owner] == 0 {
				delete(pending, owner)
				ready = append(ready, owner)
			}
		}
	}
	if len(pending) > 0 {
		return nil, fmt.Errorf("cyclic contract dependencies")
	}
	return out, nil
}
