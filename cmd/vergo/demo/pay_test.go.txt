package pay

import "testing"

func TestCanRefund(t *testing.T) {
	if !CanRefund(100, 90, 10) {
		t.Error("the last 10 should be refundable")
	}
	if CanRefund(100, 90, 11) {
		t.Error("11 is more than what is left")
	}
}

// A refund never exceeds what is left of the payment.
func RuleCanRefund(paid, refunded, amount uint64) bool {
	if refunded > paid {
		return true // not a state we allow
	}
	return !CanRefund(paid, refunded, amount) || amount <= paid-refunded
}
