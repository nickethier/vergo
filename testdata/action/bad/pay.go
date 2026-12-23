// Package pay is a module with a broken rule, a rule without a proof and one
// that holds. CI checks the action with it.
package pay

func CanRefund(paid, refunded, amount uint64) bool {
	return refunded+amount <= paid
}

func Fee(amount uint32) uint64 { return uint64(amount) / 100 }

func Sum(amounts []uint64) (total uint64) {
	for _, a := range amounts {
		total += a
	}
	return total
}
