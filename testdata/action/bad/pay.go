// Package pay is a module with a broken rule, a rule without a proof and one
// that holds. CI checks the action with it.
package pay

import "math"

func CanRefund(paid, refunded, amount uint64) bool {
	return refunded+amount <= paid
}

func Fee(amount uint32) uint64 { return uint64(amount) / 100 }

// Discounted takes more off a larger amount, with math.Pow, which Vergo has no model for.
func Discounted(cents uint32) uint32 { return uint32(math.Pow(float64(cents), 0.99)) }
