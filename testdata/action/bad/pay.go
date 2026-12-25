// Package pay is a module with a broken rule, a rule without a proof and one
// that holds. CI checks the action with it.
package pay

import (
	"math"
	"strings"
)

func CanRefund(paid, refunded, amount uint64) bool {
	return refunded+amount <= paid
}

func Fee(amount uint32) uint64 { return uint64(amount) / 100 }

// Discounted rounds up with math.Ceil, which Vergo has no model for.
func Discounted(cents uint32) uint32 { return uint32(math.Ceil(float64(cents) * 0.9)) }

func Half(price float64) float64 { return price / 2 }

func Secure(url string) bool { return strings.Contains(url, "https://") }
