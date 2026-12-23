package pay

// A refund never exceeds what is left of the payment.
func RuleCanRefund(paid, refunded, amount uint64) bool {
	if refunded > paid {
		return true // not a state we allow
	}
	return !CanRefund(paid, refunded, amount) || amount <= paid-refunded
}

// A fee is never more than the amount.
func RuleFee(amount uint32) bool { return Fee(amount) <= uint64(amount) }

// The sum of no amounts is zero.
func RuleSumEmpty(amounts []uint64) bool { return len(amounts) != 0 || Sum(amounts) == 0 }
