// Package modular contains native controls for implementation plans.
package modular

import "github.com/nickethier/vergo/pkg/contract"

// Add mutates x before returning. Its second guarantee fails on wraparound.
func Add(x, y uint8) (r uint8) {
	if contract.Spec {
		var c contract.C
		c.Requires(y != 0)
		c.Ensures(r == x+y)
		c.Ensures(r > x)
	}
	x += y
	return x
}

// Flip needs a completion root even though no result property was stated.
func Flip(x bool) (r bool) {
	if contract.Spec {
		var c contract.C
		c.Requires(!x)
	}
	return !x
}

// Vacuous has an impossible domain. Its guarantee alone is misleading.
func Vacuous(x bool) (r bool) {
	if contract.Spec {
		var c contract.C
		c.Requires(false)
		c.Ensures(false)
	}
	return x
}
