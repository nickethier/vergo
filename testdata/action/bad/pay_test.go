package pay

// A refund never exceeds what is left of the payment.
func RuleCanRefund(paid, refunded, amount uint64) bool {
	if refunded > paid {
		return true // not a state we allow
	}
	return !CanRefund(paid, refunded, amount) || amount <= paid-refunded
}

// A fee is at most one percent of the amount.
func RuleFee(amount uint32) bool { return Fee(amount) <= uint64(amount)/100 }

// A discount never raises a price.
func RuleDiscounted(cents uint32) bool { return Discounted(cents) <= cents }
