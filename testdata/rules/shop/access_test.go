package shop

import "slices"

func RuleBlockedStaysOut(b Badge, role string, blocked Set[string]) bool {
	return !blocked.Has(b.Owner) || !CanOpen(b, role, blocked)
}

func RuleAdminOpens(b Badge, role string, blocked Set[string]) bool {
	return !b.HasRole("admin") || blocked.Has(b.Owner) || CanOpen(b, role, blocked)
}

func RuleNoRolesNoEntry(owner, role string, blocked Set[string]) bool {
	return !CanOpen(Badge{Owner: owner}, role, blocked)
}

func RuleListedRole(b Badge, i int) bool {
	return i < 0 || i >= len(b.Roles) || b.HasRole(b.Roles[i])
}

func RuleGivenWins(a, b string) bool { return Given(a).Or(b) == a }

func RuleGreetingNamesGuest(name string) bool { return Greeting(Given(name)) == "Hello "+name }

func RuleUndoGivesLatest(h History[Badge], owner string) bool {
	h.Add(Badge{Owner: owner})
	b, ok := h.Undo()
	return ok && b.Owner == owner
}

func RuleUndoKeepsRest(h History[string], v string) bool {
	n := h.Len()
	h.Add(v)
	h.Undo()
	return h.Len() == n
}

func RuleOwnersLength(bs []Badge) bool { return len(Owners(bs)) == len(bs) }

func RuleLimitedText(low, v, high string) bool {
	return low > high || low <= Limited(low, v, high) && Limited(low, v, high) <= high
}

func RuleLimitedAlwaysBelowHigh(low, v, high string) bool { return Limited(low, v, high) <= high }

func RuleRolePlace(b Badge, role string) bool {
	i := slices.Index(b.Roles, role)
	return i < 0 || b.Roles[i] == role
}

func RuleRoleMissing(b Badge, role string) bool {
	return (slices.Index(b.Roles, role) < 0) == !b.HasRole(role)
}

func RuleSameRoles(a Badge) bool { return slices.Equal(a.Roles, slices.Clone(a.Roles)) }
