package shop

func RuleSaleThenRefund(t Till, cents int64) bool {
	before := t.Cash.Cents
	if cents < 0 || before < 0 || before > 1<<40 || cents > 1<<40 {
		return true
	}
	t.Sell(cents)
	ok := t.Refund(cents)
	return ok && t.Cash.Cents == before
}

func RuleRefusedRefundChangesNothing(t Till, cents int64) bool {
	before := t
	return t.Refund(cents) || t == before
}

func RuleRefundCounted(t Till, cents int64) bool {
	n := t.Refunds
	if !t.Refund(cents) {
		return true
	}
	return t.Refunds == n+1
}

func RuleDrawerNeverNegative(t Till, cents int64) bool {
	if t.Cash.Cents < 0 {
		return true
	}
	t.Refund(cents)
	return t.Cash.Cents >= 0
}

func RuleBankKeepsTotal(t Till, cents int64) bool {
	before := t.Cash.Cents
	got := t.Bank(cents)
	return t.Cash.Cents == before-got
}

func RuleRefundAlwaysWorks(t Till, cents int64) bool { return t.Refund(cents) }

func RuleShortCode(label []byte) bool {
	_, ok := ParseCode(label)
	return ok == (len(label) >= 2)
}

func RuleCodeValue(a, b byte) bool {
	n, ok := ParseCode([]byte{a, b})
	return ok && n == int(a)*256+int(b)
}
