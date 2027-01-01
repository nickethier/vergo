package unsafe

import "github.com/nickethier/vergo/pkg/contract"

// The predicate itself is undefined on an entry input.
func Identity(x uint8) (r uint8) {
	if contract.Spec {
		var c contract.C
		c.Requires(1/x > 0)
	}
	return x
}
