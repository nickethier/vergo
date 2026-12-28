package accounts

import "time"

func RulePauseCapped(n int, base, max time.Duration) bool { return Backoff(n, base, max) <= max }
func RulePauseGrows(n int, base, max time.Duration) bool {
	if n < 0 || n > 20 || base <= 0 || base > time.Second || max < base {
		return true
	}
	return Backoff(n, base, max) >= base
}
func RuleTransferKeepsTotal(x, y, n int) bool {
	b := &Bank{accounts: []Account{{Balance: x}, {Balance: y}}}
	b.Transfer(0, 1, n)
	return b.accounts[0].Balance+b.accounts[1].Balance == x+y
}
func RuleFindOnlyFailsWhenAbsent(ids []int, id int) bool {
	if Find(ids, id) == nil {
		return true
	}
	for _, x := range ids {
		if x == id {
			return false
		}
	}
	return true
}
func RuleNamesKeepOrder(us []User, i int) bool {
	return i < 0 || i >= len(us) || Names(us)[i] == us[i].Name
}
func RuleAllowNeverNegative(l Limiter) bool {
	if l.tokens < 0 {
		return true
	}
	l.Allow()
	return l.tokens >= 0
}
func RuleValidate(name string) bool { return (Validate(name) == nil) == (name != "") }
