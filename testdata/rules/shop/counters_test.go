package shop

import "context"

func RuleRackFinds(hooks, coat int, ticket string) bool {
	r := NewRack(hooks)
	if !r.Hang(ticket, coat) {
		return hooks <= 0
	}
	got, ok := r.Find(ticket)
	return ok && got == coat
}
func RuleRackKeepsOthers(r Rack, a, b string, coat int) bool {
	if r.coats == nil || a == b {
		return true
	}
	before, had := r.Find(b)
	r.Hang(a, coat)
	after, has := r.Find(b)
	return before == after && had == has
}
func RuleRackReturnsOnce(r Rack, ticket string) bool {
	r.Return(ticket)
	_, ok := r.Return(ticket)
	return !ok
}
func RuleRackAlwaysHangs(r Rack, ticket string, coat int) bool {
	return r.hooks < 1 || len(r.coats) != 0 || r.Hang(ticket, coat)
}
func RuleGuestGreetedOnce(g Guests, name string) bool {
	g.Greet(name)
	return !g.Greet(name)
}
func RuleGuestsApart(g Guests, a, b string) bool {
	if a == b {
		return true
	}
	_, before := g.seen[b]
	g.Greet(a)
	return g.Greet(b) == !before
}
func RuleSafeNotNegative(s Safe, n int) bool {
	if s.cash < 0 {
		return true
	}
	s.Pay(n)
	return s.Cash() >= 0
}
func RuleSafePaysExactly(s Safe, n int) bool {
	before := s.Cash()
	if !s.Pay(n) {
		return s.Cash() == before
	}
	return s.Cash() == before-n
}
func RuleSafePaysAll(s Safe) bool { return s.Pay(s.Cash()) }
func RuleSlipKeepsLines(s Slip, l SlipLine) bool {
	n := len(s.Lines)
	s.Add(l)
	return len(s.Lines) >= n
}
func RuleSlipFirstLine(l SlipLine) bool {
	var s Slip
	s.Add(l)
	return len(s.Lines) == 1 && s.Lines[0] == l
}
func RuleInsistNever(n int, f func() error) bool { return n > 0 || Insist(n, f) == nil }
func RuleInsistOnce(f func() error) bool         { return Insist(1, f) == nil }
func RuleUpgradeNotGold(c Club, ctx context.Context, id int) bool {
	before, err := c.Upgrade(ctx, id)
	return err != nil || before != ""
}
func RuleUpgradeFailsEmpty(c Club, ctx context.Context, id int) bool {
	before, err := c.Upgrade(ctx, id)
	return err == nil || before != "gold"
}
func RuleRenumbered(c Club, ctx context.Context, id, next int) bool {
	n, ok := c.Renumber(ctx, id, next)
	return !ok || n == next
}
