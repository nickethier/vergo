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

// A discount never raises a price.
func RuleDiscounted(price float64) bool { return !(price >= 0) || Discounted(price) <= price }
