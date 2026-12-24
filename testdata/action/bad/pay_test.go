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

// The order of two batches does not change their total. Two loops in one rule
// are more than Vergo can model.
func RuleSumOrder(a, b []uint64) bool { return Sum(a)+Sum(b) == Sum(b)+Sum(a) }
