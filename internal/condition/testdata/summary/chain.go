// Package summary exercises a three-level chain with a shared leaf.
package summary

import "github.com/nickethier/vergo/pkg/contract"

func Leaf(x uint8) (result uint8) {
	if contract.Spec {
		var c contract.C
		c.Requires(x != 0)
		c.Ensures(result == x)
	}
	// Only the leaf implementation should contain this subtraction.
	return (x + 13) - 13
}

func Middle(x uint8) (result uint8) {
	if contract.Spec {
		var c contract.C
		c.Requires(x != 0)
		c.Ensures(result == x)
	}
	return Leaf(x)
}

func Upper(flag bool, x uint8) (result uint8) {
	if contract.Spec {
		var c contract.C
		c.Requires(x != 0)
		c.Ensures(result == x)
	}
	if flag {
		return Middle(x)
	}
	return Leaf(x)
}
