package unknown

import "github.com/nickethier/vergo/pkg/contract"

func Add(x uint64) (r uint64) {
	if contract.Spec {
		var c contract.C
		c.Requires(x+1 == 100)
	}
	return x + 1
}
