package pay

// CanRefund reports whether a refund of amount is allowed.
func CanRefund(paid, refunded, amount uint64) bool {
	return refunded <= paid && amount <= paid-refunded
}
