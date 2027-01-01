package condition

import (
	"context"
	"fmt"
	"slices"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// Suggest derives one review candidate per safety site, including sites
// that may already be guarded. It neither decides which candidates are
// necessary nor adds them to the program, registry or proof plan.
func Suggest(ctx context.Context, dir string, sel mc.Selection) ([]Suggestion, error) {
	p, err := Safety(ctx, dir, sel)
	if err != nil {
		return nil, err
	}
	if len(p.Gaps) != 0 {
		return nil, fmt.Errorf("incomplete safety inventory: %v", p.Gaps[0])
	}
	if len(p.Sites) == 0 {
		return nil, nil
	}
	src, err := mc.Load(ctx, dir, sel)
	if err != nil {
		return nil, err
	}
	reg, err := mc.Prepare(src)
	if err != nil {
		return nil, err
	}
	var owners []mc.Target
	seen := map[mc.Target]bool{}
	for _, s := range p.Sites {
		if !seen[s.Owner] {
			owners = append(owners, s.Owner)
			seen[s.Owner] = true
		}
	}
	inv, err := mc.DiscoverCalls(src, owners)
	if err != nil {
		return nil, err
	}
	if len(inv.Gaps) != 0 {
		return nil, fmt.Errorf("incomplete caller inventory: %v", inv.Gaps[0])
	}
	affected := map[mc.Target][]mc.Site{}
	for _, call := range inv.Sites {
		affected[call.Callee] = append(affected[call.Callee], call)
	}
	var out []Suggestion
	remaining := logic.MaxBytes
	occurrences := logic.MaxItems
	for _, site := range p.Sites {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		s, err := suggestAt(site, reg[site.Owner])
		if err != nil {
			return nil, fmt.Errorf("%v %s: %w", site.Owner, site.Path, err)
		}
		remaining -= len(s.Candidate.Bytes()) + len(s.Sufficient.Bytes())
		occurrences -= len(affected[site.Owner])
		if remaining < 0 || occurrences < 0 {
			return nil, logic.ErrLimit
		}
		s.Affected = slices.Clone(affected[site.Owner])
		out = append(out, s)
	}
	if err := p.Validate(ctx, dir, sel); err != nil {
		return nil, err
	}
	return out, nil
}

// For safety H₁,...,Hₙ ⊢ G, propose H₁ ⇒ ... ⇒ Hₙ ⇒ G. This leaves
// unreached calls unconstrained and preserves the original bit widths.
// A separate review goal asks H₁,...,Hₙ,candidate ⊢ G. The candidate
// must never enter the original site's assumptions.
func suggestAt(site SafetySite, decl mc.Declaration) (Suggestion, error) {
	s := site.Goal.Spec()
	if len(s.Dependencies) != 0 || site.Admissible < 0 || site.Admissible > len(s.Assumptions) {
		return Suggestion{}, fmt.Errorf("unsupported safety context")
	}
	result := Suggestion{Site: site}
	candidate := s.Conclusion
	if len(s.Assumptions) > 0 {
		if len(s.Nodes)+1+len(s.Assumptions) > logic.MaxItems {
			return Suggestion{}, logic.ErrLimit
		}
		yes := uint32(len(s.Nodes))
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Const, Sort: logic.Bool, Value: 1})
		for i := len(s.Assumptions) - 1; i >= 0; i-- {
			s.Nodes = append(s.Nodes, logic.Node{Op: logic.Ite, Sort: logic.Bool, Args: []uint32{s.Assumptions[i], candidate, yes}})
			candidate = uint32(len(s.Nodes) - 1)
		}
	}
	predicate := s
	predicate.Assumptions = nil
	predicate.Conclusion = candidate
	var err error
	result.Candidate, err = logic.New(predicate)
	if err != nil {
		return Suggestion{}, err
	}
	review := s
	review.Assumptions = append(s.Assumptions, candidate)
	result.Sufficient, err = logic.New(review)
	if err != nil {
		return Suggestion{}, err
	}

	// A witness outside the authored domain or an impossible slice header
	// cannot establish that adopting this candidate leaves any legal input.
	// Other path facts must not restrict the function's entry domain.
	decl.Clauses = slices.Clone(decl.Clauses)
	for _, id := range s.Assumptions[:site.Admissible] {
		predicate.Conclusion = id
		valid, err := logic.New(predicate)
		if err != nil {
			return Suggestion{}, err
		}
		decl.Clauses = append(decl.Clauses, mc.Clause{Kind: mc.Requires, Predicate: valid})
	}
	decl.Clauses = append(decl.Clauses, mc.Clause{Kind: mc.Requires, Predicate: result.Candidate})
	result.Domain = domainReport(decl).Status
	switch result.Domain {
	case mc.Empty:
		result.Detail = "Vacuous restriction. No legal input remains."
	case mc.Unknown:
		result.Detail = "Unknown viability. Check for a legal input before adopting this restriction."
	case mc.Witnessed:
		result.Detail = "A legal input remains. Consider a local guard or implementation change before restricting callers."
	}
	return result, nil
}
