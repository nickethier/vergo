// Package pay is a module whose rules all hold. CI checks the action with it.
package pay

func CanRefund(paid, refunded, amount uint64) bool {
	return refunded <= paid && amount <= paid-refunded
}
