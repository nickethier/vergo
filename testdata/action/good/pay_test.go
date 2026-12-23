package pay

// A refund never exceeds what is left of the payment.
func RuleCanRefund(paid, refunded, amount uint64) bool {
	if refunded > paid {
		return true // not a state we allow
	}
	return !CanRefund(paid, refunded, amount) || amount <= paid-refunded
}
