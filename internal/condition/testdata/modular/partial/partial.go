package partial

import "github.com/nickethier/vergo/pkg/contract"

// Requires alone must not hide a potentially panicking implementation.
func Divide(x uint8) (r uint8) {
	if contract.Spec {
		var c contract.C
		c.Requires(x < 10)
	}
	return 1 / x
}
