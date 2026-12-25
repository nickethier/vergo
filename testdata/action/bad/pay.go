// Package pay is a module with a broken rule, a rule without a proof and one
// that holds. CI checks the action with it.
package pay

func CanRefund(paid, refunded, amount uint64) bool {
	return refunded+amount <= paid
}

func Fee(amount uint32) uint64 { return uint64(amount) / 100 }

// Discounted uses floating-point arithmetic, which Vergo has no model for.
func Discounted(price float64) float64 { return price * 0.9 }
